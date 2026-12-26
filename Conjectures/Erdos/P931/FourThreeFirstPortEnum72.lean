module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum72 : firstRowBlockCheck 72 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt72]
  decide +kernel
#print axioms firstEnum72

end Conjectures.Erdos.P931.FourThree
