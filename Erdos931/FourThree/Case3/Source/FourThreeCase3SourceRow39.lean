module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum78
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum79

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange78_1 : case3RangeCheck case3RowBlockCheck 78 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum78
#print axioms case3PortEnumRange78_1

theorem case3PortEnumRange78_2 : case3RangeCheck case3RowBlockCheck 78 2 = true := case3RangeCheck_join case3RowBlockCheck 78 1 1 case3PortEnumRange78_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum79)
#print axioms case3PortEnumRange78_2

theorem case3RowBlockChunk39 :
    (List.range 2).all (fun j => case3RowBlockCheck (78 + j)) = true := case3PortEnumRange78_2


end Conjectures.Erdos.P931.FourThree
