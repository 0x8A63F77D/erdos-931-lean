module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum6 : firstRowBlockCheck 6 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt6]
  decide +kernel
#print axioms firstEnum6

end Conjectures.Erdos.P931.FourThree
