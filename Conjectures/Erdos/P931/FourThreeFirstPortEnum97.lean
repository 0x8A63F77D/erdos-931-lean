module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum97 : firstRowBlockCheck 97 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt97]
  decide +kernel
#print axioms firstEnum97

end Conjectures.Erdos.P931.FourThree
