module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum112
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum113
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum114
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum115
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum116
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum117
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum118
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum119
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum120
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum121
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum122
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum123
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum124
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum125

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange112_1 : case2RangeCheck case2RowBlockCheck 112 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum112
#print axioms case2PortEnumRange112_1

theorem case2PortEnumRange112_2 : case2RangeCheck case2RowBlockCheck 112 2 = true := case2RangeCheck_join case2RowBlockCheck 112 1 1 case2PortEnumRange112_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum113)
#print axioms case2PortEnumRange112_2

theorem case2PortEnumRange112_3 : case2RangeCheck case2RowBlockCheck 112 3 = true := case2RangeCheck_join case2RowBlockCheck 112 2 1 case2PortEnumRange112_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum114)
#print axioms case2PortEnumRange112_3

theorem case2PortEnumRange112_4 : case2RangeCheck case2RowBlockCheck 112 4 = true := case2RangeCheck_join case2RowBlockCheck 112 3 1 case2PortEnumRange112_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum115)
#print axioms case2PortEnumRange112_4

theorem case2PortEnumRange112_5 : case2RangeCheck case2RowBlockCheck 112 5 = true := case2RangeCheck_join case2RowBlockCheck 112 4 1 case2PortEnumRange112_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum116)
#print axioms case2PortEnumRange112_5

theorem case2PortEnumRange112_6 : case2RangeCheck case2RowBlockCheck 112 6 = true := case2RangeCheck_join case2RowBlockCheck 112 5 1 case2PortEnumRange112_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum117)
#print axioms case2PortEnumRange112_6

theorem case2PortEnumRange112_7 : case2RangeCheck case2RowBlockCheck 112 7 = true := case2RangeCheck_join case2RowBlockCheck 112 6 1 case2PortEnumRange112_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum118)
#print axioms case2PortEnumRange112_7

theorem case2PortEnumRange112_8 : case2RangeCheck case2RowBlockCheck 112 8 = true := case2RangeCheck_join case2RowBlockCheck 112 7 1 case2PortEnumRange112_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum119)
#print axioms case2PortEnumRange112_8

theorem case2PortEnumRange112_9 : case2RangeCheck case2RowBlockCheck 112 9 = true := case2RangeCheck_join case2RowBlockCheck 112 8 1 case2PortEnumRange112_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum120)
#print axioms case2PortEnumRange112_9

theorem case2PortEnumRange112_10 : case2RangeCheck case2RowBlockCheck 112 10 = true := case2RangeCheck_join case2RowBlockCheck 112 9 1 case2PortEnumRange112_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum121)
#print axioms case2PortEnumRange112_10

theorem case2PortEnumRange112_11 : case2RangeCheck case2RowBlockCheck 112 11 = true := case2RangeCheck_join case2RowBlockCheck 112 10 1 case2PortEnumRange112_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum122)
#print axioms case2PortEnumRange112_11

theorem case2PortEnumRange112_12 : case2RangeCheck case2RowBlockCheck 112 12 = true := case2RangeCheck_join case2RowBlockCheck 112 11 1 case2PortEnumRange112_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum123)
#print axioms case2PortEnumRange112_12

theorem case2PortEnumRange112_13 : case2RangeCheck case2RowBlockCheck 112 13 = true := case2RangeCheck_join case2RowBlockCheck 112 12 1 case2PortEnumRange112_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum124)
#print axioms case2PortEnumRange112_13

theorem case2PortEnumRange112_14 : case2RangeCheck case2RowBlockCheck 112 14 = true := case2RangeCheck_join case2RowBlockCheck 112 13 1 case2PortEnumRange112_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum125)
#print axioms case2PortEnumRange112_14

theorem case2RowBlockChunk8 :
    (List.range 14).all (fun j => case2RowBlockCheck (112 + j)) = true := case2PortEnumRange112_14


end Conjectures.Erdos.P931.FourThree
