module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum88
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum89

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange88_1 : case3RangeCheck case3RowBlockCheck 88 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum88
#print axioms case3PortEnumRange88_1

theorem case3PortEnumRange88_2 : case3RangeCheck case3RowBlockCheck 88 2 = true := case3RangeCheck_join case3RowBlockCheck 88 1 1 case3PortEnumRange88_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum89)
#print axioms case3PortEnumRange88_2

theorem case3RowBlockChunk44 :
    (List.range 2).all (fun j => case3RowBlockCheck (88 + j)) = true := case3PortEnumRange88_2


end Conjectures.Erdos.P931.FourThree
