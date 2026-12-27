module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum128 : case3RowBlockCheck 128 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt128]
  decide +kernel
#print axioms case3Enum128

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum129 : case3RowBlockCheck 129 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt129]
  decide +kernel
#print axioms case3Enum129

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum130 : case3RowBlockCheck 130 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt130]
  decide +kernel
#print axioms case3Enum130

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum131 : case3RowBlockCheck 131 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt131]
  decide +kernel
#print axioms case3Enum131

end Conjectures.Erdos.P931.FourThree
