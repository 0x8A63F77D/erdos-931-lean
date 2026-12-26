module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum82 : firstRowBlockCheck 82 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt82]
  decide +kernel
#print axioms firstEnum82

end Conjectures.Erdos.P931.FourThree
