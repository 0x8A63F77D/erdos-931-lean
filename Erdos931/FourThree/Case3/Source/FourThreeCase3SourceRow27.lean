module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum54
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum55

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange54_1 : case3RangeCheck case3RowBlockCheck 54 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum54
#print axioms case3PortEnumRange54_1

theorem case3PortEnumRange54_2 : case3RangeCheck case3RowBlockCheck 54 2 = true := case3RangeCheck_join case3RowBlockCheck 54 1 1 case3PortEnumRange54_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum55)
#print axioms case3PortEnumRange54_2

theorem case3RowBlockChunk27 :
    (List.range 2).all (fun j => case3RowBlockCheck (54 + j)) = true := case3PortEnumRange54_2


end Conjectures.Erdos.P931.FourThree
