module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum114
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum115

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange114_1 : case3RangeCheck case3RowBlockCheck 114 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum114
#print axioms case3PortEnumRange114_1

theorem case3PortEnumRange114_2 : case3RangeCheck case3RowBlockCheck 114 2 = true := case3RangeCheck_join case3RowBlockCheck 114 1 1 case3PortEnumRange114_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum115)
#print axioms case3PortEnumRange114_2

theorem case3RowBlockChunk57 :
    (List.range 2).all (fun j => case3RowBlockCheck (114 + j)) = true := case3PortEnumRange114_2


end Conjectures.Erdos.P931.FourThree
