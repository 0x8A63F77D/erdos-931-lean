module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum15 : firstRowBlockCheck 15 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt15]
  decide +kernel
#print axioms firstEnum15

end Conjectures.Erdos.P931.FourThree
