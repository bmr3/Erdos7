"""Test that final-data checks fail on three different damaged exports.
Operate only on temporary copies. No compiler or NumPy dependency.
"""
import tempfile,shutil,subprocess,sys,json
from pathlib import Path
P=Path(__file__).resolve().parents[1]/'exact'
if not __debug__: raise RuntimeError('Assertions required')
with tempfile.TemporaryDirectory() as raw:
    p=Path(raw)
    for f in ['early.jsonl','ordinary.jsonl','projection.jsonl','terminal.jsonl','leaves.csv']:
        shutil.copyfile(P/f,p/f)
    def run():
        return subprocess.run([sys.executable,str(P/'bounds.py')],cwd=p,capture_output=True)
    assert run().returncode==0
    for file,key,change in [('terminal.jsonl','cost',1),('ordinary.jsonl','reserve',2),('leaves.csv','branch',0)]:
        path=p/file
        original=path.read_text()
        lines=original.splitlines()
        if change:
            row=json.loads(lines[0])
            row[change][0]=10**15 if change==1 else 0
            lines[0]=json.dumps(row)
        else:
            lines[-1]=lines[1]
        path.write_text('\n'.join(lines)+'\n')
        result=run()
        assert result.returncode!=0 and b'AssertionError' in result.stderr
        print('PASS rejected corrupted',key)
        path.write_text(original)
    assert run().returncode==0
    print('PASS control after restoring data')
