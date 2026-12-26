module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum52 : firstRowBlockCheck 52 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt52]
  decide +kernel
#print axioms firstEnum52

end Conjectures.Erdos.P931.FourThree
