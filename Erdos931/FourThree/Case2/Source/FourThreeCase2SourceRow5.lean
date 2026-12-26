module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum70
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum71
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum72
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum73
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum74
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum75
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum76
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum77
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum78
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum79
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum80
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum81
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum82
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum83

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange70_1 : case2RangeCheck case2RowBlockCheck 70 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum70
#print axioms case2PortEnumRange70_1

theorem case2PortEnumRange70_2 : case2RangeCheck case2RowBlockCheck 70 2 = true := case2RangeCheck_join case2RowBlockCheck 70 1 1 case2PortEnumRange70_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum71)
#print axioms case2PortEnumRange70_2

theorem case2PortEnumRange70_3 : case2RangeCheck case2RowBlockCheck 70 3 = true := case2RangeCheck_join case2RowBlockCheck 70 2 1 case2PortEnumRange70_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum72)
#print axioms case2PortEnumRange70_3

theorem case2PortEnumRange70_4 : case2RangeCheck case2RowBlockCheck 70 4 = true := case2RangeCheck_join case2RowBlockCheck 70 3 1 case2PortEnumRange70_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum73)
#print axioms case2PortEnumRange70_4

theorem case2PortEnumRange70_5 : case2RangeCheck case2RowBlockCheck 70 5 = true := case2RangeCheck_join case2RowBlockCheck 70 4 1 case2PortEnumRange70_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum74)
#print axioms case2PortEnumRange70_5

theorem case2PortEnumRange70_6 : case2RangeCheck case2RowBlockCheck 70 6 = true := case2RangeCheck_join case2RowBlockCheck 70 5 1 case2PortEnumRange70_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum75)
#print axioms case2PortEnumRange70_6

theorem case2PortEnumRange70_7 : case2RangeCheck case2RowBlockCheck 70 7 = true := case2RangeCheck_join case2RowBlockCheck 70 6 1 case2PortEnumRange70_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum76)
#print axioms case2PortEnumRange70_7

theorem case2PortEnumRange70_8 : case2RangeCheck case2RowBlockCheck 70 8 = true := case2RangeCheck_join case2RowBlockCheck 70 7 1 case2PortEnumRange70_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum77)
#print axioms case2PortEnumRange70_8

theorem case2PortEnumRange70_9 : case2RangeCheck case2RowBlockCheck 70 9 = true := case2RangeCheck_join case2RowBlockCheck 70 8 1 case2PortEnumRange70_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum78)
#print axioms case2PortEnumRange70_9

theorem case2PortEnumRange70_10 : case2RangeCheck case2RowBlockCheck 70 10 = true := case2RangeCheck_join case2RowBlockCheck 70 9 1 case2PortEnumRange70_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum79)
#print axioms case2PortEnumRange70_10

theorem case2PortEnumRange70_11 : case2RangeCheck case2RowBlockCheck 70 11 = true := case2RangeCheck_join case2RowBlockCheck 70 10 1 case2PortEnumRange70_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum80)
#print axioms case2PortEnumRange70_11

theorem case2PortEnumRange70_12 : case2RangeCheck case2RowBlockCheck 70 12 = true := case2RangeCheck_join case2RowBlockCheck 70 11 1 case2PortEnumRange70_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum81)
#print axioms case2PortEnumRange70_12

theorem case2PortEnumRange70_13 : case2RangeCheck case2RowBlockCheck 70 13 = true := case2RangeCheck_join case2RowBlockCheck 70 12 1 case2PortEnumRange70_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum82)
#print axioms case2PortEnumRange70_13

theorem case2PortEnumRange70_14 : case2RangeCheck case2RowBlockCheck 70 14 = true := case2RangeCheck_join case2RowBlockCheck 70 13 1 case2PortEnumRange70_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum83)
#print axioms case2PortEnumRange70_14

theorem case2RowBlockChunk5 :
    (List.range 14).all (fun j => case2RowBlockCheck (70 + j)) = true := case2PortEnumRange70_14


end Conjectures.Erdos.P931.FourThree
