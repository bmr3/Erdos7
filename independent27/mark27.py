"""Four disjoint contiguous pieces. Last piece intentionally uncapped."""
import sys
from pathlib import Path
for i in range(4):
    part = f'(newJobs.drop {3820*i})'
    if i < 3:
        part = f'({part}.take 3820)'
    (Path(sys.argv[1])/f'Mark27x{i}.lean').write_text(f'''import MarkCheck27
namespace FastMark27
open CommonCorner26
set_option maxRecDepth 65000
set_option Elab.async false
theorem verified{i} : {part}.all verify = true := by native_decide
#print axioms verified{i}
end FastMark27
''')
