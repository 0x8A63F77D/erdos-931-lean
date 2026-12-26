module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum94
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum95

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange94_1 : case3RangeCheck case3RowBlockCheck 94 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum94
#print axioms case3PortEnumRange94_1

theorem case3PortEnumRange94_2 : case3RangeCheck case3RowBlockCheck 94 2 = true := case3RangeCheck_join case3RowBlockCheck 94 1 1 case3PortEnumRange94_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum95)
#print axioms case3PortEnumRange94_2

theorem case3RowBlockChunk47 :
    (List.range 2).all (fun j => case3RowBlockCheck (94 + j)) = true := case3PortEnumRange94_2


end Conjectures.Erdos.P931.FourThree
