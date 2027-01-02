import sys
from pathlib import Path
for i in range(8):
    (Path(sys.argv[1])/f'High27x{i}.lean').write_text(f'''import HighCheck27
namespace High27
set_option maxRecDepth 60000
set_option Elab.async false
theorem passed{i} : (part {i}).all verify = true := by native_decide
#print axioms passed{i}
end High27
''')
