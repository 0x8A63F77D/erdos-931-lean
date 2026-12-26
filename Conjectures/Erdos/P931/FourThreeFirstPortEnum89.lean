module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum89 : firstRowBlockCheck 89 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt89]
  decide +kernel
#print axioms firstEnum89

end Conjectures.Erdos.P931.FourThree
