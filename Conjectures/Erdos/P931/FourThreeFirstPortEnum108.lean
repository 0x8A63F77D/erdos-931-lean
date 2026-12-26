module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum108 : firstRowBlockCheck 108 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt108]
  decide +kernel
#print axioms firstEnum108

end Conjectures.Erdos.P931.FourThree
