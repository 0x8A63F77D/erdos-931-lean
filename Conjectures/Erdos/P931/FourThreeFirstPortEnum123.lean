module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum123 : firstRowBlockCheck 123 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt123]
  decide +kernel
#print axioms firstEnum123

end Conjectures.Erdos.P931.FourThree
