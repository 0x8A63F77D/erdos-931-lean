module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum124
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum125

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange124_1 : case3RangeCheck case3RowBlockCheck 124 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum124
#print axioms case3PortEnumRange124_1

theorem case3PortEnumRange124_2 : case3RangeCheck case3RowBlockCheck 124 2 = true := case3RangeCheck_join case3RowBlockCheck 124 1 1 case3PortEnumRange124_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum125)
#print axioms case3PortEnumRange124_2

theorem case3RowBlockChunk62 :
    (List.range 2).all (fun j => case3RowBlockCheck (124 + j)) = true := case3PortEnumRange124_2


end Conjectures.Erdos.P931.FourThree
