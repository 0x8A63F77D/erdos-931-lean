module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum33 : firstRowBlockCheck 33 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt33]
  decide +kernel
#print axioms firstEnum33

end Conjectures.Erdos.P931.FourThree
