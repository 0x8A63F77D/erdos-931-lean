module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum6
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum7

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange6_1 : case3RangeCheck case3RowBlockCheck 6 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum6
#print axioms case3PortEnumRange6_1

theorem case3PortEnumRange6_2 : case3RangeCheck case3RowBlockCheck 6 2 = true := case3RangeCheck_join case3RowBlockCheck 6 1 1 case3PortEnumRange6_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum7)
#print axioms case3PortEnumRange6_2

theorem case3RowBlockChunk3 :
    (List.range 2).all (fun j => case3RowBlockCheck (6 + j)) = true := case3PortEnumRange6_2


end Conjectures.Erdos.P931.FourThree
