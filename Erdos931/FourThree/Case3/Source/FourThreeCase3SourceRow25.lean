module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum50
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum51

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange50_1 : case3RangeCheck case3RowBlockCheck 50 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum50
#print axioms case3PortEnumRange50_1

theorem case3PortEnumRange50_2 : case3RangeCheck case3RowBlockCheck 50 2 = true := case3RangeCheck_join case3RowBlockCheck 50 1 1 case3PortEnumRange50_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum51)
#print axioms case3PortEnumRange50_2

theorem case3RowBlockChunk25 :
    (List.range 2).all (fun j => case3RowBlockCheck (50 + j)) = true := case3PortEnumRange50_2


end Conjectures.Erdos.P931.FourThree
