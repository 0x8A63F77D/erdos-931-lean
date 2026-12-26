module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum45 : firstRowBlockCheck 45 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt45]
  decide +kernel
#print axioms firstEnum45

end Conjectures.Erdos.P931.FourThree
