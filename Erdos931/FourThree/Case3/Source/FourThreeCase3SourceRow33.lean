module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum66
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum67

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange66_1 : case3RangeCheck case3RowBlockCheck 66 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum66
#print axioms case3PortEnumRange66_1

theorem case3PortEnumRange66_2 : case3RangeCheck case3RowBlockCheck 66 2 = true := case3RangeCheck_join case3RowBlockCheck 66 1 1 case3PortEnumRange66_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum67)
#print axioms case3PortEnumRange66_2

theorem case3RowBlockChunk33 :
    (List.range 2).all (fun j => case3RowBlockCheck (66 + j)) = true := case3PortEnumRange66_2


end Conjectures.Erdos.P931.FourThree
