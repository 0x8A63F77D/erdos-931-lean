module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum104 : firstRowBlockCheck 104 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt104]
  decide +kernel
#print axioms firstEnum104

end Conjectures.Erdos.P931.FourThree
