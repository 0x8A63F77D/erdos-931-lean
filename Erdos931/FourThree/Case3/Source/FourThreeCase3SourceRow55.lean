module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum110
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum111

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange110_1 : case3RangeCheck case3RowBlockCheck 110 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum110
#print axioms case3PortEnumRange110_1

theorem case3PortEnumRange110_2 : case3RangeCheck case3RowBlockCheck 110 2 = true := case3RangeCheck_join case3RowBlockCheck 110 1 1 case3PortEnumRange110_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum111)
#print axioms case3PortEnumRange110_2

theorem case3RowBlockChunk55 :
    (List.range 2).all (fun j => case3RowBlockCheck (110 + j)) = true := case3PortEnumRange110_2


end Conjectures.Erdos.P931.FourThree
