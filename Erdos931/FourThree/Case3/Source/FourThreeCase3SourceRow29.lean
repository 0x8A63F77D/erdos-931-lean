module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum58
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum59

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange58_1 : case3RangeCheck case3RowBlockCheck 58 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum58
#print axioms case3PortEnumRange58_1

theorem case3PortEnumRange58_2 : case3RangeCheck case3RowBlockCheck 58 2 = true := case3RangeCheck_join case3RowBlockCheck 58 1 1 case3PortEnumRange58_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum59)
#print axioms case3PortEnumRange58_2

theorem case3RowBlockChunk29 :
    (List.range 2).all (fun j => case3RowBlockCheck (58 + j)) = true := case3PortEnumRange58_2


end Conjectures.Erdos.P931.FourThree
