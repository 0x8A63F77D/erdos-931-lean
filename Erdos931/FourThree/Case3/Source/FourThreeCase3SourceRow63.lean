module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum126
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum127

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange126_1 : case3RangeCheck case3RowBlockCheck 126 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum126
#print axioms case3PortEnumRange126_1

theorem case3PortEnumRange126_2 : case3RangeCheck case3RowBlockCheck 126 2 = true := case3RangeCheck_join case3RowBlockCheck 126 1 1 case3PortEnumRange126_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum127)
#print axioms case3PortEnumRange126_2

theorem case3RowBlockChunk63 :
    (List.range 2).all (fun j => case3RowBlockCheck (126 + j)) = true := case3PortEnumRange126_2


end Conjectures.Erdos.P931.FourThree
