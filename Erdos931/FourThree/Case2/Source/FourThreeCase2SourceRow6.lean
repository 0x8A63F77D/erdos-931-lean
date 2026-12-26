module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum84
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum85
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum86
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum87
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum88
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum89
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum90
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum91
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum92
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum93
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum94
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum95
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum96
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum97

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange84_1 : case2RangeCheck case2RowBlockCheck 84 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum84
#print axioms case2PortEnumRange84_1

theorem case2PortEnumRange84_2 : case2RangeCheck case2RowBlockCheck 84 2 = true := case2RangeCheck_join case2RowBlockCheck 84 1 1 case2PortEnumRange84_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum85)
#print axioms case2PortEnumRange84_2

theorem case2PortEnumRange84_3 : case2RangeCheck case2RowBlockCheck 84 3 = true := case2RangeCheck_join case2RowBlockCheck 84 2 1 case2PortEnumRange84_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum86)
#print axioms case2PortEnumRange84_3

theorem case2PortEnumRange84_4 : case2RangeCheck case2RowBlockCheck 84 4 = true := case2RangeCheck_join case2RowBlockCheck 84 3 1 case2PortEnumRange84_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum87)
#print axioms case2PortEnumRange84_4

theorem case2PortEnumRange84_5 : case2RangeCheck case2RowBlockCheck 84 5 = true := case2RangeCheck_join case2RowBlockCheck 84 4 1 case2PortEnumRange84_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum88)
#print axioms case2PortEnumRange84_5

theorem case2PortEnumRange84_6 : case2RangeCheck case2RowBlockCheck 84 6 = true := case2RangeCheck_join case2RowBlockCheck 84 5 1 case2PortEnumRange84_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum89)
#print axioms case2PortEnumRange84_6

theorem case2PortEnumRange84_7 : case2RangeCheck case2RowBlockCheck 84 7 = true := case2RangeCheck_join case2RowBlockCheck 84 6 1 case2PortEnumRange84_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum90)
#print axioms case2PortEnumRange84_7

theorem case2PortEnumRange84_8 : case2RangeCheck case2RowBlockCheck 84 8 = true := case2RangeCheck_join case2RowBlockCheck 84 7 1 case2PortEnumRange84_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum91)
#print axioms case2PortEnumRange84_8

theorem case2PortEnumRange84_9 : case2RangeCheck case2RowBlockCheck 84 9 = true := case2RangeCheck_join case2RowBlockCheck 84 8 1 case2PortEnumRange84_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum92)
#print axioms case2PortEnumRange84_9

theorem case2PortEnumRange84_10 : case2RangeCheck case2RowBlockCheck 84 10 = true := case2RangeCheck_join case2RowBlockCheck 84 9 1 case2PortEnumRange84_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum93)
#print axioms case2PortEnumRange84_10

theorem case2PortEnumRange84_11 : case2RangeCheck case2RowBlockCheck 84 11 = true := case2RangeCheck_join case2RowBlockCheck 84 10 1 case2PortEnumRange84_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum94)
#print axioms case2PortEnumRange84_11

theorem case2PortEnumRange84_12 : case2RangeCheck case2RowBlockCheck 84 12 = true := case2RangeCheck_join case2RowBlockCheck 84 11 1 case2PortEnumRange84_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum95)
#print axioms case2PortEnumRange84_12

theorem case2PortEnumRange84_13 : case2RangeCheck case2RowBlockCheck 84 13 = true := case2RangeCheck_join case2RowBlockCheck 84 12 1 case2PortEnumRange84_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum96)
#print axioms case2PortEnumRange84_13

theorem case2PortEnumRange84_14 : case2RangeCheck case2RowBlockCheck 84 14 = true := case2RangeCheck_join case2RowBlockCheck 84 13 1 case2PortEnumRange84_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum97)
#print axioms case2PortEnumRange84_14

theorem case2RowBlockChunk6 :
    (List.range 14).all (fun j => case2RowBlockCheck (84 + j)) = true := case2PortEnumRange84_14


end Conjectures.Erdos.P931.FourThree
