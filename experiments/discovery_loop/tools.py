"""MCP tools of the reasoning model in the discovery loop.

Codex starts this server for each call with the call's context (a pickle
written by the orchestrator). The tools only read and check; the
orchestrator re-checks every final answer.

Run as ``python -m experiments.discovery_loop.tools --context FILE``.
"""

from __future__ import annotations

import argparse
import pickle
from collections.abc import Callable
from pathlib import Path
from typing import Any

from id_formulas.admg import ADMG, admg_projection
from mcp.server.mcpserver import MCPServer

from discovery.loop import criterion_lang
from experiments.discovery_loop.checks import (
    graph_from_json,
    realize,
)
from experiments.linear_id_nontrivial.__main__ import _Oracle
from experiments.linear_id_nontrivial.terms import formula, summed_roles

Result = dict[str, Any]
Edges = list[dict[str, str]]
MAX_NODES = 12


def _graph(
    nodes: list[str], edges: Edges, bidirected: Edges | None = None
) -> ADMG:
    graph = graph_from_json(nodes, edges, bidirected)
    if len(graph.nodes) > MAX_NODES:
        raise ValueError(f"A graph has at most {MAX_NODES} variables.")
    return graph


def _guard(run: Callable[[], Result]) -> Result:
    try:
        return run()
    except (ValueError, KeyError, TypeError) as error:
        return {"error": str(error)}


def build_server(context: dict[str, Any]) -> MCPServer:  # noqa: C901
    server = MCPServer(
        "loop",
        instructions="Exact validity checks, m-separation and criterion "
        "evaluation for ADMGs (a DAG is an ADMG without bidirected edges).",
    )
    oracle = _Oracle()

    @server.tool()
    def d_separated(
        nodes: list[str],
        edges: Edges,
        x: list[str],
        z: list[str],
        s: list[str],
        bar: list[str] | None = None,
        under: list[str] | None = None,
        bidirected: Edges | None = None,
    ) -> Result:
        """Whether x and z are m-separated by s in the ADMG after removing
        the edges into `bar` (directed edges into them and bidirected edges
        at them) and then the directed edges out of `under` (variable
        names, not roles). Without bidirected edges this is d-separation
        in the DAG."""

        def run() -> Result:
            graph = criterion_lang.mutilate(
                realize(_graph(nodes, edges, bidirected)),
                bar or [],
                under or [],
            )
            return {"separated": criterion_lang.d_separated(graph, x, z, s)}

        return _guard(run)

    if "term" in context:
        shape = formula(context["term"])
        nested = "type" in context["term"]
        summed = summed_roles(context["term"])
        k = 2 + len(summed)
        roles = {
            criterion_lang.ROLES[i]: v
            for i, v in enumerate(["T", "Y", *summed])
        }

        def verdict(graph: ADMG) -> bool:
            if not set(roles.values()) <= set(graph.nodes):
                raise ValueError(
                    f"The graph must contain the role variables "
                    f"{sorted(roles.values())}."
                )
            if nested:
                # The formula reads only the roles, so it is valid on the
                # graph exactly when it is valid on the graph's latent
                # projection onto them, which is much cheaper to check for
                # formulas of a high degree.
                graph = admg_projection(graph, roles.values())
            return bool(oracle.check(graph, shape).valid)

        @server.tool()
        def shape_validity(
            nodes: list[str], edges: Edges, bidirected: Edges | None = None
        ) -> Result:
            """Exact verdict: is the shape (with roles on the variables
            T, Y, A, B) valid on this ADMG? Invalid verdicts are certain;
            valid ones have error probability below 2^-64."""
            return _guard(
                lambda: {"valid": verdict(_graph(nodes, edges, bidirected))}
            )

        @server.tool()
        def evaluate_criterion(criterion: str, graphs: list[Result]) -> Result:
            """Evaluate a criterion (JSON string in the criterion language)
            on ADMGs given as {"nodes": [...], "edges": [{"parent",
            "child"}], "bidirected": [{"a", "b"}]} containing the role
            variables; returns, per graph, the criterion's value and the
            exact validity verdict."""

            def run() -> Result:
                import json

                crit = json.loads(criterion)
                criterion_lang.check(crit, k)
                out = []
                for g in graphs:
                    graph = _graph(g["nodes"], g["edges"], g.get("bidirected"))
                    holds = criterion_lang.holds(crit, realize(graph), roles)
                    out.append({"holds": holds, "valid": verdict(graph)})
                return {"results": out}

            return _guard(run)

    return server


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--context", type=Path, required=True)
    args = parser.parse_args()
    with args.context.open("rb") as stream:
        context = pickle.load(stream)  # noqa: S301 - written by the orchestrator
    build_server(context).run("stdio")


if __name__ == "__main__":
    main()
