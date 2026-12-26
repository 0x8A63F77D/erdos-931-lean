module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum106
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum107

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange106_1 : case3RangeCheck case3RowBlockCheck 106 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum106
#print axioms case3PortEnumRange106_1

theorem case3PortEnumRange106_2 : case3RangeCheck case3RowBlockCheck 106 2 = true := case3RangeCheck_join case3RowBlockCheck 106 1 1 case3PortEnumRange106_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum107)
#print axioms case3PortEnumRange106_2

theorem case3RowBlockChunk53 :
    (List.range 2).all (fun j => case3RowBlockCheck (106 + j)) = true := case3PortEnumRange106_2


end Conjectures.Erdos.P931.FourThree
