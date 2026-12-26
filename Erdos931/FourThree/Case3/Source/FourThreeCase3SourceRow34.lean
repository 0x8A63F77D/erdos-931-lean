module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum68
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum69

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange68_1 : case3RangeCheck case3RowBlockCheck 68 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum68
#print axioms case3PortEnumRange68_1

theorem case3PortEnumRange68_2 : case3RangeCheck case3RowBlockCheck 68 2 = true := case3RangeCheck_join case3RowBlockCheck 68 1 1 case3PortEnumRange68_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum69)
#print axioms case3PortEnumRange68_2

theorem case3RowBlockChunk34 :
    (List.range 2).all (fun j => case3RowBlockCheck (68 + j)) = true := case3PortEnumRange68_2


end Conjectures.Erdos.P931.FourThree
