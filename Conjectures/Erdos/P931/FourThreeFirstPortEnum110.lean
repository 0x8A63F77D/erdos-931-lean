module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum110 : firstRowBlockCheck 110 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt110]
  decide +kernel
#print axioms firstEnum110

end Conjectures.Erdos.P931.FourThree
