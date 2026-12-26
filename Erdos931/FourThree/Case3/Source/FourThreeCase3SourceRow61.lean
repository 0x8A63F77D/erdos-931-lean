module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum122
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum123

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange122_1 : case3RangeCheck case3RowBlockCheck 122 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum122
#print axioms case3PortEnumRange122_1

theorem case3PortEnumRange122_2 : case3RangeCheck case3RowBlockCheck 122 2 = true := case3RangeCheck_join case3RowBlockCheck 122 1 1 case3PortEnumRange122_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum123)
#print axioms case3PortEnumRange122_2

theorem case3RowBlockChunk61 :
    (List.range 2).all (fun j => case3RowBlockCheck (122 + j)) = true := case3PortEnumRange122_2


end Conjectures.Erdos.P931.FourThree
