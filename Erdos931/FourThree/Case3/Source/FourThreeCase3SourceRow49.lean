module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum98
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum99

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange98_1 : case3RangeCheck case3RowBlockCheck 98 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum98
#print axioms case3PortEnumRange98_1

theorem case3PortEnumRange98_2 : case3RangeCheck case3RowBlockCheck 98 2 = true := case3RangeCheck_join case3RowBlockCheck 98 1 1 case3PortEnumRange98_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum99)
#print axioms case3PortEnumRange98_2

theorem case3RowBlockChunk49 :
    (List.range 2).all (fun j => case3RowBlockCheck (98 + j)) = true := case3PortEnumRange98_2


end Conjectures.Erdos.P931.FourThree
