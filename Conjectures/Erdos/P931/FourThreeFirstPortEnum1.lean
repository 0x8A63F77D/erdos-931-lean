module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum1 : firstRowBlockCheck 1 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt1]
  decide +kernel
#print axioms firstEnum1

end Conjectures.Erdos.P931.FourThree
