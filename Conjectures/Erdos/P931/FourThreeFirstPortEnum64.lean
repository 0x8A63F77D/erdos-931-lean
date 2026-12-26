module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum64 : firstRowBlockCheck 64 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt64]
  decide +kernel
#print axioms firstEnum64

end Conjectures.Erdos.P931.FourThree
