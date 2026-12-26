module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum20 : firstRowBlockCheck 20 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt20]
  decide +kernel
#print axioms firstEnum20

end Conjectures.Erdos.P931.FourThree
