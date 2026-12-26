module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum14
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum15

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange14_1 : case3RangeCheck case3RowBlockCheck 14 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum14
#print axioms case3PortEnumRange14_1

theorem case3PortEnumRange14_2 : case3RangeCheck case3RowBlockCheck 14 2 = true := case3RangeCheck_join case3RowBlockCheck 14 1 1 case3PortEnumRange14_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum15)
#print axioms case3PortEnumRange14_2

theorem case3RowBlockChunk7 :
    (List.range 2).all (fun j => case3RowBlockCheck (14 + j)) = true := case3PortEnumRange14_2


end Conjectures.Erdos.P931.FourThree
