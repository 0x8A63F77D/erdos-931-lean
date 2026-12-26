module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum60
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum61

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange60_1 : case3RangeCheck case3RowBlockCheck 60 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum60
#print axioms case3PortEnumRange60_1

theorem case3PortEnumRange60_2 : case3RangeCheck case3RowBlockCheck 60 2 = true := case3RangeCheck_join case3RowBlockCheck 60 1 1 case3PortEnumRange60_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum61)
#print axioms case3PortEnumRange60_2

theorem case3RowBlockChunk30 :
    (List.range 2).all (fun j => case3RowBlockCheck (60 + j)) = true := case3PortEnumRange60_2


end Conjectures.Erdos.P931.FourThree
