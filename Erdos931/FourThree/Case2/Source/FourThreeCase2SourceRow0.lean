module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum0
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum1
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum2
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum3
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum4
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum5
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum6
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum7
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum8
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum9
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum10
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum11
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum12
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum13

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange0_1 : case2RangeCheck case2RowBlockCheck 0 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum0
#print axioms case2PortEnumRange0_1

theorem case2PortEnumRange0_2 : case2RangeCheck case2RowBlockCheck 0 2 = true := case2RangeCheck_join case2RowBlockCheck 0 1 1 case2PortEnumRange0_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum1)
#print axioms case2PortEnumRange0_2

theorem case2PortEnumRange0_3 : case2RangeCheck case2RowBlockCheck 0 3 = true := case2RangeCheck_join case2RowBlockCheck 0 2 1 case2PortEnumRange0_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum2)
#print axioms case2PortEnumRange0_3

theorem case2PortEnumRange0_4 : case2RangeCheck case2RowBlockCheck 0 4 = true := case2RangeCheck_join case2RowBlockCheck 0 3 1 case2PortEnumRange0_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum3)
#print axioms case2PortEnumRange0_4

theorem case2PortEnumRange0_5 : case2RangeCheck case2RowBlockCheck 0 5 = true := case2RangeCheck_join case2RowBlockCheck 0 4 1 case2PortEnumRange0_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum4)
#print axioms case2PortEnumRange0_5

theorem case2PortEnumRange0_6 : case2RangeCheck case2RowBlockCheck 0 6 = true := case2RangeCheck_join case2RowBlockCheck 0 5 1 case2PortEnumRange0_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum5)
#print axioms case2PortEnumRange0_6

theorem case2PortEnumRange0_7 : case2RangeCheck case2RowBlockCheck 0 7 = true := case2RangeCheck_join case2RowBlockCheck 0 6 1 case2PortEnumRange0_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum6)
#print axioms case2PortEnumRange0_7

theorem case2PortEnumRange0_8 : case2RangeCheck case2RowBlockCheck 0 8 = true := case2RangeCheck_join case2RowBlockCheck 0 7 1 case2PortEnumRange0_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum7)
#print axioms case2PortEnumRange0_8

theorem case2PortEnumRange0_9 : case2RangeCheck case2RowBlockCheck 0 9 = true := case2RangeCheck_join case2RowBlockCheck 0 8 1 case2PortEnumRange0_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum8)
#print axioms case2PortEnumRange0_9

theorem case2PortEnumRange0_10 : case2RangeCheck case2RowBlockCheck 0 10 = true := case2RangeCheck_join case2RowBlockCheck 0 9 1 case2PortEnumRange0_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum9)
#print axioms case2PortEnumRange0_10

theorem case2PortEnumRange0_11 : case2RangeCheck case2RowBlockCheck 0 11 = true := case2RangeCheck_join case2RowBlockCheck 0 10 1 case2PortEnumRange0_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum10)
#print axioms case2PortEnumRange0_11

theorem case2PortEnumRange0_12 : case2RangeCheck case2RowBlockCheck 0 12 = true := case2RangeCheck_join case2RowBlockCheck 0 11 1 case2PortEnumRange0_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum11)
#print axioms case2PortEnumRange0_12

theorem case2PortEnumRange0_13 : case2RangeCheck case2RowBlockCheck 0 13 = true := case2RangeCheck_join case2RowBlockCheck 0 12 1 case2PortEnumRange0_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum12)
#print axioms case2PortEnumRange0_13

theorem case2PortEnumRange0_14 : case2RangeCheck case2RowBlockCheck 0 14 = true := case2RangeCheck_join case2RowBlockCheck 0 13 1 case2PortEnumRange0_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum13)
#print axioms case2PortEnumRange0_14

theorem case2RowBlockChunk0 :
    (List.range 14).all (fun j => case2RowBlockCheck j) = true := by simpa only [case2RangeCheck, Nat.zero_add] using case2PortEnumRange0_14


end Conjectures.Erdos.P931.FourThree
