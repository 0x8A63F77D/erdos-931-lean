module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum72
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum73

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange72_1 : case3RangeCheck case3RowBlockCheck 72 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum72
#print axioms case3PortEnumRange72_1

theorem case3PortEnumRange72_2 : case3RangeCheck case3RowBlockCheck 72 2 = true := case3RangeCheck_join case3RowBlockCheck 72 1 1 case3PortEnumRange72_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum73)
#print axioms case3PortEnumRange72_2

theorem case3RowBlockChunk36 :
    (List.range 2).all (fun j => case3RowBlockCheck (72 + j)) = true := case3PortEnumRange72_2


end Conjectures.Erdos.P931.FourThree
