import sys
from pathlib import Path
for i in range(6):
    (Path(sys.argv[1])/f'LowLeaf27x{i}.lean').write_text(f'''import LeafLow27
namespace Spatial27
set_option maxRecDepth 60000
set_option Elab.async false
theorem leafLowPart{i} : (leafPack {i}).all leafLow = true := by native_decide
#print axioms leafLowPart{i}
end Spatial27
''')
