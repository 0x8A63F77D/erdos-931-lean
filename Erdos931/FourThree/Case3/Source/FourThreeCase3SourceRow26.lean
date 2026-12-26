module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum52
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum53

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange52_1 : case3RangeCheck case3RowBlockCheck 52 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum52
#print axioms case3PortEnumRange52_1

theorem case3PortEnumRange52_2 : case3RangeCheck case3RowBlockCheck 52 2 = true := case3RangeCheck_join case3RowBlockCheck 52 1 1 case3PortEnumRange52_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum53)
#print axioms case3PortEnumRange52_2

theorem case3RowBlockChunk26 :
    (List.range 2).all (fun j => case3RowBlockCheck (52 + j)) = true := case3PortEnumRange52_2


end Conjectures.Erdos.P931.FourThree
