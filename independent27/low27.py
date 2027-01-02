import sys
from pathlib import Path
for i in range(10):
    (Path(sys.argv[1])/f'Low27x{i}.lean').write_text(f'''import SpatialCheck27
namespace Spatial27
set_option maxRecDepth 60000
set_option Elab.async false
theorem low{i} : (pack {i}).all low = true := by native_decide
#print axioms low{i}
end Spatial27
''')
