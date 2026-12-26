module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum43 : firstRowBlockCheck 43 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt43]
  decide +kernel
#print axioms firstEnum43

end Conjectures.Erdos.P931.FourThree
