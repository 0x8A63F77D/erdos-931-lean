module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum118
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum119

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange118_1 : case3RangeCheck case3RowBlockCheck 118 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum118
#print axioms case3PortEnumRange118_1

theorem case3PortEnumRange118_2 : case3RangeCheck case3RowBlockCheck 118 2 = true := case3RangeCheck_join case3RowBlockCheck 118 1 1 case3PortEnumRange118_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum119)
#print axioms case3PortEnumRange118_2

theorem case3RowBlockChunk59 :
    (List.range 2).all (fun j => case3RowBlockCheck (118 + j)) = true := case3PortEnumRange118_2


end Conjectures.Erdos.P931.FourThree
