module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum32 : firstRowBlockCheck 32 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt32]
  decide +kernel
#print axioms firstEnum32

end Conjectures.Erdos.P931.FourThree
