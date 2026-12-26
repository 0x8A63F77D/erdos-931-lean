module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum28
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum29
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum30
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum31
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum32
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum33
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum34
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum35
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum36
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum37
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum38
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum39
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum40
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum41

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange28_1 : case2RangeCheck case2RowBlockCheck 28 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum28
#print axioms case2PortEnumRange28_1

theorem case2PortEnumRange28_2 : case2RangeCheck case2RowBlockCheck 28 2 = true := case2RangeCheck_join case2RowBlockCheck 28 1 1 case2PortEnumRange28_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum29)
#print axioms case2PortEnumRange28_2

theorem case2PortEnumRange28_3 : case2RangeCheck case2RowBlockCheck 28 3 = true := case2RangeCheck_join case2RowBlockCheck 28 2 1 case2PortEnumRange28_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum30)
#print axioms case2PortEnumRange28_3

theorem case2PortEnumRange28_4 : case2RangeCheck case2RowBlockCheck 28 4 = true := case2RangeCheck_join case2RowBlockCheck 28 3 1 case2PortEnumRange28_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum31)
#print axioms case2PortEnumRange28_4

theorem case2PortEnumRange28_5 : case2RangeCheck case2RowBlockCheck 28 5 = true := case2RangeCheck_join case2RowBlockCheck 28 4 1 case2PortEnumRange28_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum32)
#print axioms case2PortEnumRange28_5

theorem case2PortEnumRange28_6 : case2RangeCheck case2RowBlockCheck 28 6 = true := case2RangeCheck_join case2RowBlockCheck 28 5 1 case2PortEnumRange28_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum33)
#print axioms case2PortEnumRange28_6

theorem case2PortEnumRange28_7 : case2RangeCheck case2RowBlockCheck 28 7 = true := case2RangeCheck_join case2RowBlockCheck 28 6 1 case2PortEnumRange28_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum34)
#print axioms case2PortEnumRange28_7

theorem case2PortEnumRange28_8 : case2RangeCheck case2RowBlockCheck 28 8 = true := case2RangeCheck_join case2RowBlockCheck 28 7 1 case2PortEnumRange28_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum35)
#print axioms case2PortEnumRange28_8

theorem case2PortEnumRange28_9 : case2RangeCheck case2RowBlockCheck 28 9 = true := case2RangeCheck_join case2RowBlockCheck 28 8 1 case2PortEnumRange28_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum36)
#print axioms case2PortEnumRange28_9

theorem case2PortEnumRange28_10 : case2RangeCheck case2RowBlockCheck 28 10 = true := case2RangeCheck_join case2RowBlockCheck 28 9 1 case2PortEnumRange28_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum37)
#print axioms case2PortEnumRange28_10

theorem case2PortEnumRange28_11 : case2RangeCheck case2RowBlockCheck 28 11 = true := case2RangeCheck_join case2RowBlockCheck 28 10 1 case2PortEnumRange28_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum38)
#print axioms case2PortEnumRange28_11

theorem case2PortEnumRange28_12 : case2RangeCheck case2RowBlockCheck 28 12 = true := case2RangeCheck_join case2RowBlockCheck 28 11 1 case2PortEnumRange28_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum39)
#print axioms case2PortEnumRange28_12

theorem case2PortEnumRange28_13 : case2RangeCheck case2RowBlockCheck 28 13 = true := case2RangeCheck_join case2RowBlockCheck 28 12 1 case2PortEnumRange28_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum40)
#print axioms case2PortEnumRange28_13

theorem case2PortEnumRange28_14 : case2RangeCheck case2RowBlockCheck 28 14 = true := case2RangeCheck_join case2RowBlockCheck 28 13 1 case2PortEnumRange28_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum41)
#print axioms case2PortEnumRange28_14

theorem case2RowBlockChunk2 :
    (List.range 14).all (fun j => case2RowBlockCheck (28 + j)) = true := case2PortEnumRange28_14


end Conjectures.Erdos.P931.FourThree
