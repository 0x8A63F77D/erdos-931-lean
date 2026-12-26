module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum57 : firstRowBlockCheck 57 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt57]
  decide +kernel
#print axioms firstEnum57

end Conjectures.Erdos.P931.FourThree
