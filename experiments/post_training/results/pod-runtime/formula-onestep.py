from pathlib import Path
import sys
from post_training import TrainingConfig,train
from dataclasses import replace
mode, label = sys.argv[1:]
c=TrainingConfig.from_file(Path(f"experiments/post_training/{mode}.example.json"))
snap=next(Path("/workspace/hf-cache/hub/models--Qwen--Qwen2.5-0.5B-Instruct/snapshots").iterdir())
model=replace(c.model,name_or_path=str(snap),local_files_only=True)
train(replace(c,model=model,max_steps=1,save_steps=1,batch_size=4,gradient_accumulation_steps=1,max_completion_length=768 if mode=="branch" else 128,output_dir=Path(f"/workspace/formula-runs/{mode}-{label}")))
