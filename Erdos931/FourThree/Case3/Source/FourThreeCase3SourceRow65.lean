module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum130
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum131

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange130_1 : case3RangeCheck case3RowBlockCheck 130 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum130
#print axioms case3PortEnumRange130_1

theorem case3PortEnumRange130_2 : case3RangeCheck case3RowBlockCheck 130 2 = true := case3RangeCheck_join case3RowBlockCheck 130 1 1 case3PortEnumRange130_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum131)
#print axioms case3PortEnumRange130_2

theorem case3RowBlockChunk65 :
    (List.range 2).all (fun j => case3RowBlockCheck (130 + j)) = true := case3PortEnumRange130_2


end Conjectures.Erdos.P931.FourThree
