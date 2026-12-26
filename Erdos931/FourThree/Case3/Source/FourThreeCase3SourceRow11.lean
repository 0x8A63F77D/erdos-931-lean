module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum22
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum23

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange22_1 : case3RangeCheck case3RowBlockCheck 22 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum22
#print axioms case3PortEnumRange22_1

theorem case3PortEnumRange22_2 : case3RangeCheck case3RowBlockCheck 22 2 = true := case3RangeCheck_join case3RowBlockCheck 22 1 1 case3PortEnumRange22_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum23)
#print axioms case3PortEnumRange22_2

theorem case3RowBlockChunk11 :
    (List.range 2).all (fun j => case3RowBlockCheck (22 + j)) = true := case3PortEnumRange22_2


end Conjectures.Erdos.P931.FourThree
