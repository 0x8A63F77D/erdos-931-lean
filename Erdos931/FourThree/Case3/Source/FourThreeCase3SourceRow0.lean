module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum0
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange0_1 : case3RangeCheck case3RowBlockCheck 0 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum0
#print axioms case3PortEnumRange0_1

theorem case3PortEnumRange0_2 : case3RangeCheck case3RowBlockCheck 0 2 = true := case3RangeCheck_join case3RowBlockCheck 0 1 1 case3PortEnumRange0_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum1)
#print axioms case3PortEnumRange0_2

theorem case3RowBlockChunk0 :
    (List.range 2).all (fun j => case3RowBlockCheck j) = true := by simpa only [case3RangeCheck, Nat.zero_add] using case3PortEnumRange0_2


end Conjectures.Erdos.P931.FourThree
