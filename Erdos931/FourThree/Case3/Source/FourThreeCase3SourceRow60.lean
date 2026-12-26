module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum120
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum121

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange120_1 : case3RangeCheck case3RowBlockCheck 120 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum120
#print axioms case3PortEnumRange120_1

theorem case3PortEnumRange120_2 : case3RangeCheck case3RowBlockCheck 120 2 = true := case3RangeCheck_join case3RowBlockCheck 120 1 1 case3PortEnumRange120_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum121)
#print axioms case3PortEnumRange120_2

theorem case3RowBlockChunk60 :
    (List.range 2).all (fun j => case3RowBlockCheck (120 + j)) = true := case3PortEnumRange120_2


end Conjectures.Erdos.P931.FourThree
