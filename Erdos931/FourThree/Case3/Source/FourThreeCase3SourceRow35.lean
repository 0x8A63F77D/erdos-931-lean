module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum70
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum71

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange70_1 : case3RangeCheck case3RowBlockCheck 70 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum70
#print axioms case3PortEnumRange70_1

theorem case3PortEnumRange70_2 : case3RangeCheck case3RowBlockCheck 70 2 = true := case3RangeCheck_join case3RowBlockCheck 70 1 1 case3PortEnumRange70_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum71)
#print axioms case3PortEnumRange70_2

theorem case3RowBlockChunk35 :
    (List.range 2).all (fun j => case3RowBlockCheck (70 + j)) = true := case3PortEnumRange70_2


end Conjectures.Erdos.P931.FourThree
