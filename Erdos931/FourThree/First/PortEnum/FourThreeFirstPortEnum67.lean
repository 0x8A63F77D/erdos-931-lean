module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum67 : firstRowBlockCheck 67 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt67]
  decide +kernel
#print axioms firstEnum67

end Conjectures.Erdos.P931.FourThree
