module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum100
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum101

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange100_1 : case3RangeCheck case3RowBlockCheck 100 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum100
#print axioms case3PortEnumRange100_1

theorem case3PortEnumRange100_2 : case3RangeCheck case3RowBlockCheck 100 2 = true := case3RangeCheck_join case3RowBlockCheck 100 1 1 case3PortEnumRange100_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum101)
#print axioms case3PortEnumRange100_2

theorem case3RowBlockChunk50 :
    (List.range 2).all (fun j => case3RowBlockCheck (100 + j)) = true := case3PortEnumRange100_2


end Conjectures.Erdos.P931.FourThree
