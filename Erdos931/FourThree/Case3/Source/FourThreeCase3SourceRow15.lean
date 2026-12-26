module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum30
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum31

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange30_1 : case3RangeCheck case3RowBlockCheck 30 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum30
#print axioms case3PortEnumRange30_1

theorem case3PortEnumRange30_2 : case3RangeCheck case3RowBlockCheck 30 2 = true := case3RangeCheck_join case3RowBlockCheck 30 1 1 case3PortEnumRange30_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum31)
#print axioms case3PortEnumRange30_2

theorem case3RowBlockChunk15 :
    (List.range 2).all (fun j => case3RowBlockCheck (30 + j)) = true := case3PortEnumRange30_2


end Conjectures.Erdos.P931.FourThree
