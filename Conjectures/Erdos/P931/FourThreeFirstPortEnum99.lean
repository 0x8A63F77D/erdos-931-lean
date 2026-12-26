module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum99 : firstRowBlockCheck 99 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt99]
  decide +kernel
#print axioms firstEnum99

end Conjectures.Erdos.P931.FourThree
