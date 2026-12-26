module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum56
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum57

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange56_1 : case3RangeCheck case3RowBlockCheck 56 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum56
#print axioms case3PortEnumRange56_1

theorem case3PortEnumRange56_2 : case3RangeCheck case3RowBlockCheck 56 2 = true := case3RangeCheck_join case3RowBlockCheck 56 1 1 case3PortEnumRange56_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum57)
#print axioms case3PortEnumRange56_2

theorem case3RowBlockChunk28 :
    (List.range 2).all (fun j => case3RowBlockCheck (56 + j)) = true := case3PortEnumRange56_2


end Conjectures.Erdos.P931.FourThree
