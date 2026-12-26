module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum40
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum41

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange40_1 : case3RangeCheck case3RowBlockCheck 40 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum40
#print axioms case3PortEnumRange40_1

theorem case3PortEnumRange40_2 : case3RangeCheck case3RowBlockCheck 40 2 = true := case3RangeCheck_join case3RowBlockCheck 40 1 1 case3PortEnumRange40_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum41)
#print axioms case3PortEnumRange40_2

theorem case3RowBlockChunk20 :
    (List.range 2).all (fun j => case3RowBlockCheck (40 + j)) = true := case3PortEnumRange40_2


end Conjectures.Erdos.P931.FourThree
