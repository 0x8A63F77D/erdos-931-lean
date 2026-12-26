module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum112 : firstRowBlockCheck 112 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt112]
  decide +kernel
#print axioms firstEnum112

end Conjectures.Erdos.P931.FourThree
