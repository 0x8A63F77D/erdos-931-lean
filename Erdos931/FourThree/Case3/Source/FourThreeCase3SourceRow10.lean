module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum20
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum21

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange20_1 : case3RangeCheck case3RowBlockCheck 20 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum20
#print axioms case3PortEnumRange20_1

theorem case3PortEnumRange20_2 : case3RangeCheck case3RowBlockCheck 20 2 = true := case3RangeCheck_join case3RowBlockCheck 20 1 1 case3PortEnumRange20_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum21)
#print axioms case3PortEnumRange20_2

theorem case3RowBlockChunk10 :
    (List.range 2).all (fun j => case3RowBlockCheck (20 + j)) = true := case3PortEnumRange20_2


end Conjectures.Erdos.P931.FourThree
