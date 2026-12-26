module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum42
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum43
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum44
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum45
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum46
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum47
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum48
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum49
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum50
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum51
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum52
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum53
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum54
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum55

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange42_1 : case2RangeCheck case2RowBlockCheck 42 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum42
#print axioms case2PortEnumRange42_1

theorem case2PortEnumRange42_2 : case2RangeCheck case2RowBlockCheck 42 2 = true := case2RangeCheck_join case2RowBlockCheck 42 1 1 case2PortEnumRange42_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum43)
#print axioms case2PortEnumRange42_2

theorem case2PortEnumRange42_3 : case2RangeCheck case2RowBlockCheck 42 3 = true := case2RangeCheck_join case2RowBlockCheck 42 2 1 case2PortEnumRange42_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum44)
#print axioms case2PortEnumRange42_3

theorem case2PortEnumRange42_4 : case2RangeCheck case2RowBlockCheck 42 4 = true := case2RangeCheck_join case2RowBlockCheck 42 3 1 case2PortEnumRange42_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum45)
#print axioms case2PortEnumRange42_4

theorem case2PortEnumRange42_5 : case2RangeCheck case2RowBlockCheck 42 5 = true := case2RangeCheck_join case2RowBlockCheck 42 4 1 case2PortEnumRange42_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum46)
#print axioms case2PortEnumRange42_5

theorem case2PortEnumRange42_6 : case2RangeCheck case2RowBlockCheck 42 6 = true := case2RangeCheck_join case2RowBlockCheck 42 5 1 case2PortEnumRange42_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum47)
#print axioms case2PortEnumRange42_6

theorem case2PortEnumRange42_7 : case2RangeCheck case2RowBlockCheck 42 7 = true := case2RangeCheck_join case2RowBlockCheck 42 6 1 case2PortEnumRange42_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum48)
#print axioms case2PortEnumRange42_7

theorem case2PortEnumRange42_8 : case2RangeCheck case2RowBlockCheck 42 8 = true := case2RangeCheck_join case2RowBlockCheck 42 7 1 case2PortEnumRange42_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum49)
#print axioms case2PortEnumRange42_8

theorem case2PortEnumRange42_9 : case2RangeCheck case2RowBlockCheck 42 9 = true := case2RangeCheck_join case2RowBlockCheck 42 8 1 case2PortEnumRange42_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum50)
#print axioms case2PortEnumRange42_9

theorem case2PortEnumRange42_10 : case2RangeCheck case2RowBlockCheck 42 10 = true := case2RangeCheck_join case2RowBlockCheck 42 9 1 case2PortEnumRange42_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum51)
#print axioms case2PortEnumRange42_10

theorem case2PortEnumRange42_11 : case2RangeCheck case2RowBlockCheck 42 11 = true := case2RangeCheck_join case2RowBlockCheck 42 10 1 case2PortEnumRange42_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum52)
#print axioms case2PortEnumRange42_11

theorem case2PortEnumRange42_12 : case2RangeCheck case2RowBlockCheck 42 12 = true := case2RangeCheck_join case2RowBlockCheck 42 11 1 case2PortEnumRange42_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum53)
#print axioms case2PortEnumRange42_12

theorem case2PortEnumRange42_13 : case2RangeCheck case2RowBlockCheck 42 13 = true := case2RangeCheck_join case2RowBlockCheck 42 12 1 case2PortEnumRange42_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum54)
#print axioms case2PortEnumRange42_13

theorem case2PortEnumRange42_14 : case2RangeCheck case2RowBlockCheck 42 14 = true := case2RangeCheck_join case2RowBlockCheck 42 13 1 case2PortEnumRange42_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum55)
#print axioms case2PortEnumRange42_14

theorem case2RowBlockChunk3 :
    (List.range 14).all (fun j => case2RowBlockCheck (42 + j)) = true := case2PortEnumRange42_14


end Conjectures.Erdos.P931.FourThree
