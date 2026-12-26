module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum63 : firstRowBlockCheck 63 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt63]
  decide +kernel
#print axioms firstEnum63

end Conjectures.Erdos.P931.FourThree
