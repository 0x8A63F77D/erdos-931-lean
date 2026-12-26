module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum32
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum33

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange32_1 : case3RangeCheck case3RowBlockCheck 32 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum32
#print axioms case3PortEnumRange32_1

theorem case3PortEnumRange32_2 : case3RangeCheck case3RowBlockCheck 32 2 = true := case3RangeCheck_join case3RowBlockCheck 32 1 1 case3PortEnumRange32_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum33)
#print axioms case3PortEnumRange32_2

theorem case3RowBlockChunk16 :
    (List.range 2).all (fun j => case3RowBlockCheck (32 + j)) = true := case3PortEnumRange32_2


end Conjectures.Erdos.P931.FourThree
