module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum92
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum93

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange92_1 : case3RangeCheck case3RowBlockCheck 92 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum92
#print axioms case3PortEnumRange92_1

theorem case3PortEnumRange92_2 : case3RangeCheck case3RowBlockCheck 92 2 = true := case3RangeCheck_join case3RowBlockCheck 92 1 1 case3PortEnumRange92_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum93)
#print axioms case3PortEnumRange92_2

theorem case3RowBlockChunk46 :
    (List.range 2).all (fun j => case3RowBlockCheck (92 + j)) = true := case3PortEnumRange92_2


end Conjectures.Erdos.P931.FourThree
