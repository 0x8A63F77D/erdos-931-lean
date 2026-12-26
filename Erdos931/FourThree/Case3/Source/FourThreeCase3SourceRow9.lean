module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum18
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum19

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange18_1 : case3RangeCheck case3RowBlockCheck 18 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum18
#print axioms case3PortEnumRange18_1

theorem case3PortEnumRange18_2 : case3RangeCheck case3RowBlockCheck 18 2 = true := case3RangeCheck_join case3RowBlockCheck 18 1 1 case3PortEnumRange18_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum19)
#print axioms case3PortEnumRange18_2

theorem case3RowBlockChunk9 :
    (List.range 2).all (fun j => case3RowBlockCheck (18 + j)) = true := case3PortEnumRange18_2


end Conjectures.Erdos.P931.FourThree
