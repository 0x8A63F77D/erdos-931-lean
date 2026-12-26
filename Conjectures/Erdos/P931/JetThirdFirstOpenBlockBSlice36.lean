module
public import Conjectures.Erdos.P931.JetThirdFirstOpenCached
public import Conjectures.Erdos.P931.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstBlockBSlice36 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 36 12 = true := by decide +kernel
end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstBlockBSlice36
