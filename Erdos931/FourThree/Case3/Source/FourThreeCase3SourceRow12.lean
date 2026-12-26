module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum24
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum25

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange24_1 : case3RangeCheck case3RowBlockCheck 24 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum24
#print axioms case3PortEnumRange24_1

theorem case3PortEnumRange24_2 : case3RangeCheck case3RowBlockCheck 24 2 = true := case3RangeCheck_join case3RowBlockCheck 24 1 1 case3PortEnumRange24_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum25)
#print axioms case3PortEnumRange24_2

theorem case3RowBlockChunk12 :
    (List.range 2).all (fun j => case3RowBlockCheck (24 + j)) = true := case3PortEnumRange24_2


end Conjectures.Erdos.P931.FourThree
