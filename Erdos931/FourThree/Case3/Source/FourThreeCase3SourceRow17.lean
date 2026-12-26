module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum34
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum35

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange34_1 : case3RangeCheck case3RowBlockCheck 34 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum34
#print axioms case3PortEnumRange34_1

theorem case3PortEnumRange34_2 : case3RangeCheck case3RowBlockCheck 34 2 = true := case3RangeCheck_join case3RowBlockCheck 34 1 1 case3PortEnumRange34_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum35)
#print axioms case3PortEnumRange34_2

theorem case3RowBlockChunk17 :
    (List.range 2).all (fun j => case3RowBlockCheck (34 + j)) = true := case3PortEnumRange34_2


end Conjectures.Erdos.P931.FourThree
