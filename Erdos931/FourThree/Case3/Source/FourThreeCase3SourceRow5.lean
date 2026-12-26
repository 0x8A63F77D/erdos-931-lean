module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum10
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum11

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange10_1 : case3RangeCheck case3RowBlockCheck 10 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum10
#print axioms case3PortEnumRange10_1

theorem case3PortEnumRange10_2 : case3RangeCheck case3RowBlockCheck 10 2 = true := case3RangeCheck_join case3RowBlockCheck 10 1 1 case3PortEnumRange10_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum11)
#print axioms case3PortEnumRange10_2

theorem case3RowBlockChunk5 :
    (List.range 2).all (fun j => case3RowBlockCheck (10 + j)) = true := case3PortEnumRange10_2


end Conjectures.Erdos.P931.FourThree
