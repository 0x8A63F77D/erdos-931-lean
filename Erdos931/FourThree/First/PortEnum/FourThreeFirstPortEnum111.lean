module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum111 : firstRowBlockCheck 111 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt111]
  decide +kernel
#print axioms firstEnum111

end Conjectures.Erdos.P931.FourThree
