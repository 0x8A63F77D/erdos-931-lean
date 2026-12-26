module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum48
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum49

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange48_1 : case3RangeCheck case3RowBlockCheck 48 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum48
#print axioms case3PortEnumRange48_1

theorem case3PortEnumRange48_2 : case3RangeCheck case3RowBlockCheck 48 2 = true := case3RangeCheck_join case3RowBlockCheck 48 1 1 case3PortEnumRange48_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum49)
#print axioms case3PortEnumRange48_2

theorem case3RowBlockChunk24 :
    (List.range 2).all (fun j => case3RowBlockCheck (48 + j)) = true := case3PortEnumRange48_2


end Conjectures.Erdos.P931.FourThree
