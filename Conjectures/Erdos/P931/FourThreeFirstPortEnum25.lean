module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum25 : firstRowBlockCheck 25 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt25]
  decide +kernel
#print axioms firstEnum25

end Conjectures.Erdos.P931.FourThree
