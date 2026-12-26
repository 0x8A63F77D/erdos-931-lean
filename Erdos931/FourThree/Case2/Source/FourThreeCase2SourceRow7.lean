module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum98
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum99
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum100
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum101
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum102
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum103
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum104
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum105
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum106
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum107
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum108
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum109
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum110
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum111

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange98_1 : case2RangeCheck case2RowBlockCheck 98 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum98
#print axioms case2PortEnumRange98_1

theorem case2PortEnumRange98_2 : case2RangeCheck case2RowBlockCheck 98 2 = true := case2RangeCheck_join case2RowBlockCheck 98 1 1 case2PortEnumRange98_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum99)
#print axioms case2PortEnumRange98_2

theorem case2PortEnumRange98_3 : case2RangeCheck case2RowBlockCheck 98 3 = true := case2RangeCheck_join case2RowBlockCheck 98 2 1 case2PortEnumRange98_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum100)
#print axioms case2PortEnumRange98_3

theorem case2PortEnumRange98_4 : case2RangeCheck case2RowBlockCheck 98 4 = true := case2RangeCheck_join case2RowBlockCheck 98 3 1 case2PortEnumRange98_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum101)
#print axioms case2PortEnumRange98_4

theorem case2PortEnumRange98_5 : case2RangeCheck case2RowBlockCheck 98 5 = true := case2RangeCheck_join case2RowBlockCheck 98 4 1 case2PortEnumRange98_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum102)
#print axioms case2PortEnumRange98_5

theorem case2PortEnumRange98_6 : case2RangeCheck case2RowBlockCheck 98 6 = true := case2RangeCheck_join case2RowBlockCheck 98 5 1 case2PortEnumRange98_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum103)
#print axioms case2PortEnumRange98_6

theorem case2PortEnumRange98_7 : case2RangeCheck case2RowBlockCheck 98 7 = true := case2RangeCheck_join case2RowBlockCheck 98 6 1 case2PortEnumRange98_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum104)
#print axioms case2PortEnumRange98_7

theorem case2PortEnumRange98_8 : case2RangeCheck case2RowBlockCheck 98 8 = true := case2RangeCheck_join case2RowBlockCheck 98 7 1 case2PortEnumRange98_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum105)
#print axioms case2PortEnumRange98_8

theorem case2PortEnumRange98_9 : case2RangeCheck case2RowBlockCheck 98 9 = true := case2RangeCheck_join case2RowBlockCheck 98 8 1 case2PortEnumRange98_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum106)
#print axioms case2PortEnumRange98_9

theorem case2PortEnumRange98_10 : case2RangeCheck case2RowBlockCheck 98 10 = true := case2RangeCheck_join case2RowBlockCheck 98 9 1 case2PortEnumRange98_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum107)
#print axioms case2PortEnumRange98_10

theorem case2PortEnumRange98_11 : case2RangeCheck case2RowBlockCheck 98 11 = true := case2RangeCheck_join case2RowBlockCheck 98 10 1 case2PortEnumRange98_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum108)
#print axioms case2PortEnumRange98_11

theorem case2PortEnumRange98_12 : case2RangeCheck case2RowBlockCheck 98 12 = true := case2RangeCheck_join case2RowBlockCheck 98 11 1 case2PortEnumRange98_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum109)
#print axioms case2PortEnumRange98_12

theorem case2PortEnumRange98_13 : case2RangeCheck case2RowBlockCheck 98 13 = true := case2RangeCheck_join case2RowBlockCheck 98 12 1 case2PortEnumRange98_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum110)
#print axioms case2PortEnumRange98_13

theorem case2PortEnumRange98_14 : case2RangeCheck case2RowBlockCheck 98 14 = true := case2RangeCheck_join case2RowBlockCheck 98 13 1 case2PortEnumRange98_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum111)
#print axioms case2PortEnumRange98_14

theorem case2RowBlockChunk7 :
    (List.range 14).all (fun j => case2RowBlockCheck (98 + j)) = true := case2PortEnumRange98_14


end Conjectures.Erdos.P931.FourThree
