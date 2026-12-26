module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum61 : firstRowBlockCheck 61 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt61]
  decide +kernel
#print axioms firstEnum61

end Conjectures.Erdos.P931.FourThree
