module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum128
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum129

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange128_1 : case3RangeCheck case3RowBlockCheck 128 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum128
#print axioms case3PortEnumRange128_1

theorem case3PortEnumRange128_2 : case3RangeCheck case3RowBlockCheck 128 2 = true := case3RangeCheck_join case3RowBlockCheck 128 1 1 case3PortEnumRange128_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum129)
#print axioms case3PortEnumRange128_2

theorem case3RowBlockChunk64 :
    (List.range 2).all (fun j => case3RowBlockCheck (128 + j)) = true := case3PortEnumRange128_2


end Conjectures.Erdos.P931.FourThree
