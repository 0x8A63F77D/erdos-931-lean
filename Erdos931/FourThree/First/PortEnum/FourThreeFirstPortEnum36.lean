module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum36 : firstRowBlockCheck 36 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt36]
  decide +kernel
#print axioms firstEnum36

end Conjectures.Erdos.P931.FourThree
