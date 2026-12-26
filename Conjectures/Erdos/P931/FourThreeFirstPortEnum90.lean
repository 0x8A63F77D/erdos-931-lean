module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum90 : firstRowBlockCheck 90 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt90]
  decide +kernel
#print axioms firstEnum90

end Conjectures.Erdos.P931.FourThree
