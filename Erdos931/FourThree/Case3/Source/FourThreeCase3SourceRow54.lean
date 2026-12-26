module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum108
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum109

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange108_1 : case3RangeCheck case3RowBlockCheck 108 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum108
#print axioms case3PortEnumRange108_1

theorem case3PortEnumRange108_2 : case3RangeCheck case3RowBlockCheck 108 2 = true := case3RangeCheck_join case3RowBlockCheck 108 1 1 case3PortEnumRange108_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum109)
#print axioms case3PortEnumRange108_2

theorem case3RowBlockChunk54 :
    (List.range 2).all (fun j => case3RowBlockCheck (108 + j)) = true := case3PortEnumRange108_2


end Conjectures.Erdos.P931.FourThree
