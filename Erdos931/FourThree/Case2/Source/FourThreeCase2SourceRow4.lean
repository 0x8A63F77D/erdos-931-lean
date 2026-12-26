module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum56
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum57
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum58
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum59
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum60
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum61
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum62
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum63
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum64
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum65
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum66
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum67
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum68
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum69

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange56_1 : case2RangeCheck case2RowBlockCheck 56 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum56
#print axioms case2PortEnumRange56_1

theorem case2PortEnumRange56_2 : case2RangeCheck case2RowBlockCheck 56 2 = true := case2RangeCheck_join case2RowBlockCheck 56 1 1 case2PortEnumRange56_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum57)
#print axioms case2PortEnumRange56_2

theorem case2PortEnumRange56_3 : case2RangeCheck case2RowBlockCheck 56 3 = true := case2RangeCheck_join case2RowBlockCheck 56 2 1 case2PortEnumRange56_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum58)
#print axioms case2PortEnumRange56_3

theorem case2PortEnumRange56_4 : case2RangeCheck case2RowBlockCheck 56 4 = true := case2RangeCheck_join case2RowBlockCheck 56 3 1 case2PortEnumRange56_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum59)
#print axioms case2PortEnumRange56_4

theorem case2PortEnumRange56_5 : case2RangeCheck case2RowBlockCheck 56 5 = true := case2RangeCheck_join case2RowBlockCheck 56 4 1 case2PortEnumRange56_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum60)
#print axioms case2PortEnumRange56_5

theorem case2PortEnumRange56_6 : case2RangeCheck case2RowBlockCheck 56 6 = true := case2RangeCheck_join case2RowBlockCheck 56 5 1 case2PortEnumRange56_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum61)
#print axioms case2PortEnumRange56_6

theorem case2PortEnumRange56_7 : case2RangeCheck case2RowBlockCheck 56 7 = true := case2RangeCheck_join case2RowBlockCheck 56 6 1 case2PortEnumRange56_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum62)
#print axioms case2PortEnumRange56_7

theorem case2PortEnumRange56_8 : case2RangeCheck case2RowBlockCheck 56 8 = true := case2RangeCheck_join case2RowBlockCheck 56 7 1 case2PortEnumRange56_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum63)
#print axioms case2PortEnumRange56_8

theorem case2PortEnumRange56_9 : case2RangeCheck case2RowBlockCheck 56 9 = true := case2RangeCheck_join case2RowBlockCheck 56 8 1 case2PortEnumRange56_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum64)
#print axioms case2PortEnumRange56_9

theorem case2PortEnumRange56_10 : case2RangeCheck case2RowBlockCheck 56 10 = true := case2RangeCheck_join case2RowBlockCheck 56 9 1 case2PortEnumRange56_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum65)
#print axioms case2PortEnumRange56_10

theorem case2PortEnumRange56_11 : case2RangeCheck case2RowBlockCheck 56 11 = true := case2RangeCheck_join case2RowBlockCheck 56 10 1 case2PortEnumRange56_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum66)
#print axioms case2PortEnumRange56_11

theorem case2PortEnumRange56_12 : case2RangeCheck case2RowBlockCheck 56 12 = true := case2RangeCheck_join case2RowBlockCheck 56 11 1 case2PortEnumRange56_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum67)
#print axioms case2PortEnumRange56_12

theorem case2PortEnumRange56_13 : case2RangeCheck case2RowBlockCheck 56 13 = true := case2RangeCheck_join case2RowBlockCheck 56 12 1 case2PortEnumRange56_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum68)
#print axioms case2PortEnumRange56_13

theorem case2PortEnumRange56_14 : case2RangeCheck case2RowBlockCheck 56 14 = true := case2RangeCheck_join case2RowBlockCheck 56 13 1 case2PortEnumRange56_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum69)
#print axioms case2PortEnumRange56_14

theorem case2RowBlockChunk4 :
    (List.range 14).all (fun j => case2RowBlockCheck (56 + j)) = true := case2PortEnumRange56_14


end Conjectures.Erdos.P931.FourThree
