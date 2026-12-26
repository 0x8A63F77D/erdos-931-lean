module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum86
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum87

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange86_1 : case3RangeCheck case3RowBlockCheck 86 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum86
#print axioms case3PortEnumRange86_1

theorem case3PortEnumRange86_2 : case3RangeCheck case3RowBlockCheck 86 2 = true := case3RangeCheck_join case3RowBlockCheck 86 1 1 case3PortEnumRange86_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum87)
#print axioms case3PortEnumRange86_2

theorem case3RowBlockChunk43 :
    (List.range 2).all (fun j => case3RowBlockCheck (86 + j)) = true := case3PortEnumRange86_2


end Conjectures.Erdos.P931.FourThree
