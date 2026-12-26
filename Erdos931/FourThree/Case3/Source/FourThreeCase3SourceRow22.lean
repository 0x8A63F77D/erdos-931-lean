module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum44
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum45

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange44_1 : case3RangeCheck case3RowBlockCheck 44 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum44
#print axioms case3PortEnumRange44_1

theorem case3PortEnumRange44_2 : case3RangeCheck case3RowBlockCheck 44 2 = true := case3RangeCheck_join case3RowBlockCheck 44 1 1 case3PortEnumRange44_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum45)
#print axioms case3PortEnumRange44_2

theorem case3RowBlockChunk22 :
    (List.range 2).all (fun j => case3RowBlockCheck (44 + j)) = true := case3PortEnumRange44_2


end Conjectures.Erdos.P931.FourThree
