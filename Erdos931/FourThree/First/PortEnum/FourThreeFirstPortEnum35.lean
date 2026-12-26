module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum35 : firstRowBlockCheck 35 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt35]
  decide +kernel
#print axioms firstEnum35

end Conjectures.Erdos.P931.FourThree
