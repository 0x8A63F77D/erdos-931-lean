module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum46
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum47

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange46_1 : case3RangeCheck case3RowBlockCheck 46 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum46
#print axioms case3PortEnumRange46_1

theorem case3PortEnumRange46_2 : case3RangeCheck case3RowBlockCheck 46 2 = true := case3RangeCheck_join case3RowBlockCheck 46 1 1 case3PortEnumRange46_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum47)
#print axioms case3PortEnumRange46_2

theorem case3RowBlockChunk23 :
    (List.range 2).all (fun j => case3RowBlockCheck (46 + j)) = true := case3PortEnumRange46_2


end Conjectures.Erdos.P931.FourThree
