module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum74
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum75

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange74_1 : case3RangeCheck case3RowBlockCheck 74 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum74
#print axioms case3PortEnumRange74_1

theorem case3PortEnumRange74_2 : case3RangeCheck case3RowBlockCheck 74 2 = true := case3RangeCheck_join case3RowBlockCheck 74 1 1 case3PortEnumRange74_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum75)
#print axioms case3PortEnumRange74_2

theorem case3RowBlockChunk37 :
    (List.range 2).all (fun j => case3RowBlockCheck (74 + j)) = true := case3PortEnumRange74_2


end Conjectures.Erdos.P931.FourThree
