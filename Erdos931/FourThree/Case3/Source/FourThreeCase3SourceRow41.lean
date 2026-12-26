module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum82
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum83

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange82_1 : case3RangeCheck case3RowBlockCheck 82 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum82
#print axioms case3PortEnumRange82_1

theorem case3PortEnumRange82_2 : case3RangeCheck case3RowBlockCheck 82 2 = true := case3RangeCheck_join case3RowBlockCheck 82 1 1 case3PortEnumRange82_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum83)
#print axioms case3PortEnumRange82_2

theorem case3RowBlockChunk41 :
    (List.range 2).all (fun j => case3RowBlockCheck (82 + j)) = true := case3PortEnumRange82_2


end Conjectures.Erdos.P931.FourThree
