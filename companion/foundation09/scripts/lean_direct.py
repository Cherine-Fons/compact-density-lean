"""Run exact Lean directly over pinned compiled dependency paths."""
from pathlib import Path
import os,sys,subprocess
from pinned_toolchain import lean_bin
root=Path(__file__).resolve().parents[1]
toolchain=lean_bin()
paths=[root/'.lake/build/lib/lean',root.parent/'compatibility0934/.lake/build/lib/lean']
paths.extend(a/'.lake/build/lib/lean' for a in (root/'.lake/packages').iterdir() if (a/'.lake/build/lib/lean').exists())
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,paths));env['PATH']=str(toolchain)+os.pathsep+env.get('PATH','')
raise SystemExit(subprocess.call([str(toolchain/'lean'),*sys.argv[1:]],cwd=root,env=env))
