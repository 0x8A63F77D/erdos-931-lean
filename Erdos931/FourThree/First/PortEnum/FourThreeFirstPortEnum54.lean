module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum54 : firstRowBlockCheck 54 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt54]
  decide +kernel
#print axioms firstEnum54

end Conjectures.Erdos.P931.FourThree
