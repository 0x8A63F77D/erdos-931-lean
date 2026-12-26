module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum59 : firstRowBlockCheck 59 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt59]
  decide +kernel
#print axioms firstEnum59

end Conjectures.Erdos.P931.FourThree
