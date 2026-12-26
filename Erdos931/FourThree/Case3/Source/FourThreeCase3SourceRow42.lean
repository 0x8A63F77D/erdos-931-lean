module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum84
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum85

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange84_1 : case3RangeCheck case3RowBlockCheck 84 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum84
#print axioms case3PortEnumRange84_1

theorem case3PortEnumRange84_2 : case3RangeCheck case3RowBlockCheck 84 2 = true := case3RangeCheck_join case3RowBlockCheck 84 1 1 case3PortEnumRange84_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum85)
#print axioms case3PortEnumRange84_2

theorem case3RowBlockChunk42 :
    (List.range 2).all (fun j => case3RowBlockCheck (84 + j)) = true := case3PortEnumRange84_2


end Conjectures.Erdos.P931.FourThree
