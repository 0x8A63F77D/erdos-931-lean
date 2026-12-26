module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum16 : firstRowBlockCheck 16 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt16]
  decide +kernel
#print axioms firstEnum16

end Conjectures.Erdos.P931.FourThree
