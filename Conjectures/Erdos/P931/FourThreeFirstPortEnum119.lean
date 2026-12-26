module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum119 : firstRowBlockCheck 119 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt119]
  decide +kernel
#print axioms firstEnum119

end Conjectures.Erdos.P931.FourThree
