module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum36
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum37

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange36_1 : case3RangeCheck case3RowBlockCheck 36 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum36
#print axioms case3PortEnumRange36_1

theorem case3PortEnumRange36_2 : case3RangeCheck case3RowBlockCheck 36 2 = true := case3RangeCheck_join case3RowBlockCheck 36 1 1 case3PortEnumRange36_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum37)
#print axioms case3PortEnumRange36_2

theorem case3RowBlockChunk18 :
    (List.range 2).all (fun j => case3RowBlockCheck (36 + j)) = true := case3PortEnumRange36_2


end Conjectures.Erdos.P931.FourThree
