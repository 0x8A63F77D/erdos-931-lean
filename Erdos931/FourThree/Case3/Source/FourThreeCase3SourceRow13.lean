module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum26
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum27

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange26_1 : case3RangeCheck case3RowBlockCheck 26 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum26
#print axioms case3PortEnumRange26_1

theorem case3PortEnumRange26_2 : case3RangeCheck case3RowBlockCheck 26 2 = true := case3RangeCheck_join case3RowBlockCheck 26 1 1 case3PortEnumRange26_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum27)
#print axioms case3PortEnumRange26_2

theorem case3RowBlockChunk13 :
    (List.range 2).all (fun j => case3RowBlockCheck (26 + j)) = true := case3PortEnumRange26_2


end Conjectures.Erdos.P931.FourThree
