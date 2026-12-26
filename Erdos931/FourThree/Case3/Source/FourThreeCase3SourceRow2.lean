module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum4
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum5

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange4_1 : case3RangeCheck case3RowBlockCheck 4 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum4
#print axioms case3PortEnumRange4_1

theorem case3PortEnumRange4_2 : case3RangeCheck case3RowBlockCheck 4 2 = true := case3RangeCheck_join case3RowBlockCheck 4 1 1 case3PortEnumRange4_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum5)
#print axioms case3PortEnumRange4_2

theorem case3RowBlockChunk2 :
    (List.range 2).all (fun j => case3RowBlockCheck (4 + j)) = true := case3PortEnumRange4_2


end Conjectures.Erdos.P931.FourThree
