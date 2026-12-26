module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum102
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum103

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange102_1 : case3RangeCheck case3RowBlockCheck 102 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum102
#print axioms case3PortEnumRange102_1

theorem case3PortEnumRange102_2 : case3RangeCheck case3RowBlockCheck 102 2 = true := case3RangeCheck_join case3RowBlockCheck 102 1 1 case3PortEnumRange102_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum103)
#print axioms case3PortEnumRange102_2

theorem case3RowBlockChunk51 :
    (List.range 2).all (fun j => case3RowBlockCheck (102 + j)) = true := case3PortEnumRange102_2


end Conjectures.Erdos.P931.FourThree
