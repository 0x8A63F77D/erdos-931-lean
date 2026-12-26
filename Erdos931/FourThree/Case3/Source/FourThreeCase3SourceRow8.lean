module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum16
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum17

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange16_1 : case3RangeCheck case3RowBlockCheck 16 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum16
#print axioms case3PortEnumRange16_1

theorem case3PortEnumRange16_2 : case3RangeCheck case3RowBlockCheck 16 2 = true := case3RangeCheck_join case3RowBlockCheck 16 1 1 case3PortEnumRange16_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum17)
#print axioms case3PortEnumRange16_2

theorem case3RowBlockChunk8 :
    (List.range 2).all (fun j => case3RowBlockCheck (16 + j)) = true := case3PortEnumRange16_2


end Conjectures.Erdos.P931.FourThree
