module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum26 : firstRowBlockCheck 26 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt26]
  decide +kernel
#print axioms firstEnum26

end Conjectures.Erdos.P931.FourThree
