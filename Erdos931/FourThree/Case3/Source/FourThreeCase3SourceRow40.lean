module
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum80
public import Erdos931.FourThree.Case3.PortEnum.FourThreeCase3PortEnum81

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortEnumRange80_1 : case3RangeCheck case3RowBlockCheck 80 1 = true := by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum80
#print axioms case3PortEnumRange80_1

theorem case3PortEnumRange80_2 : case3RangeCheck case3RowBlockCheck 80 2 = true := case3RangeCheck_join case3RowBlockCheck 80 1 1 case3PortEnumRange80_1 (by simpa only [case3RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case3Enum81)
#print axioms case3PortEnumRange80_2

theorem case3RowBlockChunk40 :
    (List.range 2).all (fun j => case3RowBlockCheck (80 + j)) = true := case3PortEnumRange80_2


end Conjectures.Erdos.P931.FourThree
