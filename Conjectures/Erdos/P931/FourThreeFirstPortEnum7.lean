module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum7 : firstRowBlockCheck 7 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt7]
  decide +kernel
#print axioms firstEnum7

end Conjectures.Erdos.P931.FourThree
