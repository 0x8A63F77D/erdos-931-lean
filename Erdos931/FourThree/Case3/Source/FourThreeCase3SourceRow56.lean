module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum112
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum113

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange112_1 : case3RangeCheck case3RowBlockCheck 112 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum112
#print axioms case3PortEnumRange112_1

theorem case3PortEnumRange112_2 : case3RangeCheck case3RowBlockCheck 112 2 = true := case3RangeCheck_join case3RowBlockCheck 112 1 1 case3PortEnumRange112_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum113)
#print axioms case3PortEnumRange112_2

theorem case3RowBlockChunk56 :
    (List.range 2).all (fun j => case3RowBlockCheck (112 + j)) = true := case3PortEnumRange112_2


end Conjectures.Erdos.P931.FourThree
