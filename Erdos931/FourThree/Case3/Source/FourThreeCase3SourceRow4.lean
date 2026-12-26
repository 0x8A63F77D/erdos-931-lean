module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum8
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum9

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange8_1 : case3RangeCheck case3RowBlockCheck 8 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum8
#print axioms case3PortEnumRange8_1

theorem case3PortEnumRange8_2 : case3RangeCheck case3RowBlockCheck 8 2 = true := case3RangeCheck_join case3RowBlockCheck 8 1 1 case3PortEnumRange8_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum9)
#print axioms case3PortEnumRange8_2

theorem case3RowBlockChunk4 :
    (List.range 2).all (fun j => case3RowBlockCheck (8 + j)) = true := case3PortEnumRange8_2


end Conjectures.Erdos.P931.FourThree
