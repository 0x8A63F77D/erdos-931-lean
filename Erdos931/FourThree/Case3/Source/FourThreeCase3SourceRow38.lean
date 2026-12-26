module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum76
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum77

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange76_1 : case3RangeCheck case3RowBlockCheck 76 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum76
#print axioms case3PortEnumRange76_1

theorem case3PortEnumRange76_2 : case3RangeCheck case3RowBlockCheck 76 2 = true := case3RangeCheck_join case3RowBlockCheck 76 1 1 case3PortEnumRange76_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum77)
#print axioms case3PortEnumRange76_2

theorem case3RowBlockChunk38 :
    (List.range 2).all (fun j => case3RowBlockCheck (76 + j)) = true := case3PortEnumRange76_2


end Conjectures.Erdos.P931.FourThree
