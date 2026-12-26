module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum125 : firstRowBlockCheck 125 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt125]
  decide +kernel
#print axioms firstEnum125

end Conjectures.Erdos.P931.FourThree
