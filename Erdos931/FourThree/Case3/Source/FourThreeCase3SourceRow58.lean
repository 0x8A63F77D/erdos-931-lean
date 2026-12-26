module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum116
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum117

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange116_1 : case3RangeCheck case3RowBlockCheck 116 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum116
#print axioms case3PortEnumRange116_1

theorem case3PortEnumRange116_2 : case3RangeCheck case3RowBlockCheck 116 2 = true := case3RangeCheck_join case3RowBlockCheck 116 1 1 case3PortEnumRange116_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum117)
#print axioms case3PortEnumRange116_2

theorem case3RowBlockChunk58 :
    (List.range 2).all (fun j => case3RowBlockCheck (116 + j)) = true := case3PortEnumRange116_2


end Conjectures.Erdos.P931.FourThree
