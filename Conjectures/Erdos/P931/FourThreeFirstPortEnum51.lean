module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum51 : firstRowBlockCheck 51 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt51]
  decide +kernel
#print axioms firstEnum51

end Conjectures.Erdos.P931.FourThree
