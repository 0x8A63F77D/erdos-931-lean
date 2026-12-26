module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum12
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum13

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange12_1 : case3RangeCheck case3RowBlockCheck 12 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum12
#print axioms case3PortEnumRange12_1

theorem case3PortEnumRange12_2 : case3RangeCheck case3RowBlockCheck 12 2 = true := case3RangeCheck_join case3RowBlockCheck 12 1 1 case3PortEnumRange12_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum13)
#print axioms case3PortEnumRange12_2

theorem case3RowBlockChunk6 :
    (List.range 2).all (fun j => case3RowBlockCheck (12 + j)) = true := case3PortEnumRange12_2


end Conjectures.Erdos.P931.FourThree
