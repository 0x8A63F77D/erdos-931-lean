module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum49 : firstRowBlockCheck 49 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt49]
  decide +kernel
#print axioms firstEnum49

end Conjectures.Erdos.P931.FourThree
