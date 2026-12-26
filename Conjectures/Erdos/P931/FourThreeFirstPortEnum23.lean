module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum23 : firstRowBlockCheck 23 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt23]
  decide +kernel
#print axioms firstEnum23

end Conjectures.Erdos.P931.FourThree
