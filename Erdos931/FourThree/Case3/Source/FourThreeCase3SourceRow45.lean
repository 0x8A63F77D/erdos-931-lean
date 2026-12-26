module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum90
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum91

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange90_1 : case3RangeCheck case3RowBlockCheck 90 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum90
#print axioms case3PortEnumRange90_1

theorem case3PortEnumRange90_2 : case3RangeCheck case3RowBlockCheck 90 2 = true := case3RangeCheck_join case3RowBlockCheck 90 1 1 case3PortEnumRange90_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum91)
#print axioms case3PortEnumRange90_2

theorem case3RowBlockChunk45 :
    (List.range 2).all (fun j => case3RowBlockCheck (90 + j)) = true := case3PortEnumRange90_2


end Conjectures.Erdos.P931.FourThree
