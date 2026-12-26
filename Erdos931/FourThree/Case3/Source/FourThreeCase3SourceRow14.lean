module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum28
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum29

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange28_1 : case3RangeCheck case3RowBlockCheck 28 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum28
#print axioms case3PortEnumRange28_1

theorem case3PortEnumRange28_2 : case3RangeCheck case3RowBlockCheck 28 2 = true := case3RangeCheck_join case3RowBlockCheck 28 1 1 case3PortEnumRange28_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum29)
#print axioms case3PortEnumRange28_2

theorem case3RowBlockChunk14 :
    (List.range 2).all (fun j => case3RowBlockCheck (28 + j)) = true := case3PortEnumRange28_2


end Conjectures.Erdos.P931.FourThree
