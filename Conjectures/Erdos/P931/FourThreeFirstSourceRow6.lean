module
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum84
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum85
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum86
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum87
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum88
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum89
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum90
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum91
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum92
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum93
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum94
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum95
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum96
public import Conjectures.Erdos.P931.FourThreeFirstPortEnum97

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange84_1 : firstRangeCheck firstRowBlockCheck 84 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum84
#print axioms firstPortEnumRange84_1

theorem firstPortEnumRange84_2 : firstRangeCheck firstRowBlockCheck 84 2 = true := firstRangeCheck_join firstRowBlockCheck 84 1 1 firstPortEnumRange84_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum85)
#print axioms firstPortEnumRange84_2

theorem firstPortEnumRange84_3 : firstRangeCheck firstRowBlockCheck 84 3 = true := firstRangeCheck_join firstRowBlockCheck 84 2 1 firstPortEnumRange84_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum86)
#print axioms firstPortEnumRange84_3

theorem firstPortEnumRange84_4 : firstRangeCheck firstRowBlockCheck 84 4 = true := firstRangeCheck_join firstRowBlockCheck 84 3 1 firstPortEnumRange84_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum87)
#print axioms firstPortEnumRange84_4

theorem firstPortEnumRange84_5 : firstRangeCheck firstRowBlockCheck 84 5 = true := firstRangeCheck_join firstRowBlockCheck 84 4 1 firstPortEnumRange84_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum88)
#print axioms firstPortEnumRange84_5

theorem firstPortEnumRange84_6 : firstRangeCheck firstRowBlockCheck 84 6 = true := firstRangeCheck_join firstRowBlockCheck 84 5 1 firstPortEnumRange84_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum89)
#print axioms firstPortEnumRange84_6

theorem firstPortEnumRange84_7 : firstRangeCheck firstRowBlockCheck 84 7 = true := firstRangeCheck_join firstRowBlockCheck 84 6 1 firstPortEnumRange84_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum90)
#print axioms firstPortEnumRange84_7

theorem firstPortEnumRange84_8 : firstRangeCheck firstRowBlockCheck 84 8 = true := firstRangeCheck_join firstRowBlockCheck 84 7 1 firstPortEnumRange84_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum91)
#print axioms firstPortEnumRange84_8

theorem firstPortEnumRange84_9 : firstRangeCheck firstRowBlockCheck 84 9 = true := firstRangeCheck_join firstRowBlockCheck 84 8 1 firstPortEnumRange84_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum92)
#print axioms firstPortEnumRange84_9

theorem firstPortEnumRange84_10 : firstRangeCheck firstRowBlockCheck 84 10 = true := firstRangeCheck_join firstRowBlockCheck 84 9 1 firstPortEnumRange84_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum93)
#print axioms firstPortEnumRange84_10

theorem firstPortEnumRange84_11 : firstRangeCheck firstRowBlockCheck 84 11 = true := firstRangeCheck_join firstRowBlockCheck 84 10 1 firstPortEnumRange84_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum94)
#print axioms firstPortEnumRange84_11

theorem firstPortEnumRange84_12 : firstRangeCheck firstRowBlockCheck 84 12 = true := firstRangeCheck_join firstRowBlockCheck 84 11 1 firstPortEnumRange84_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum95)
#print axioms firstPortEnumRange84_12

theorem firstPortEnumRange84_13 : firstRangeCheck firstRowBlockCheck 84 13 = true := firstRangeCheck_join firstRowBlockCheck 84 12 1 firstPortEnumRange84_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum96)
#print axioms firstPortEnumRange84_13

theorem firstPortEnumRange84_14 : firstRangeCheck firstRowBlockCheck 84 14 = true := firstRangeCheck_join firstRowBlockCheck 84 13 1 firstPortEnumRange84_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum97)
#print axioms firstPortEnumRange84_14

theorem firstRowBlockChunk6 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 6 + j)) = true := firstPortEnumRange84_14


end Conjectures.Erdos.P931.FourThree
