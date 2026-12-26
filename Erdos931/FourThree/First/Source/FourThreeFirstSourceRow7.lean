module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum98
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum99
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum100
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum101
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum102
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum103
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum104
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum105
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum106
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum107
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum108
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum109
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum110
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum111

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange98_1 : firstRangeCheck firstRowBlockCheck 98 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum98
#print axioms firstPortEnumRange98_1

theorem firstPortEnumRange98_2 : firstRangeCheck firstRowBlockCheck 98 2 = true := firstRangeCheck_join firstRowBlockCheck 98 1 1 firstPortEnumRange98_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum99)
#print axioms firstPortEnumRange98_2

theorem firstPortEnumRange98_3 : firstRangeCheck firstRowBlockCheck 98 3 = true := firstRangeCheck_join firstRowBlockCheck 98 2 1 firstPortEnumRange98_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum100)
#print axioms firstPortEnumRange98_3

theorem firstPortEnumRange98_4 : firstRangeCheck firstRowBlockCheck 98 4 = true := firstRangeCheck_join firstRowBlockCheck 98 3 1 firstPortEnumRange98_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum101)
#print axioms firstPortEnumRange98_4

theorem firstPortEnumRange98_5 : firstRangeCheck firstRowBlockCheck 98 5 = true := firstRangeCheck_join firstRowBlockCheck 98 4 1 firstPortEnumRange98_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum102)
#print axioms firstPortEnumRange98_5

theorem firstPortEnumRange98_6 : firstRangeCheck firstRowBlockCheck 98 6 = true := firstRangeCheck_join firstRowBlockCheck 98 5 1 firstPortEnumRange98_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum103)
#print axioms firstPortEnumRange98_6

theorem firstPortEnumRange98_7 : firstRangeCheck firstRowBlockCheck 98 7 = true := firstRangeCheck_join firstRowBlockCheck 98 6 1 firstPortEnumRange98_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum104)
#print axioms firstPortEnumRange98_7

theorem firstPortEnumRange98_8 : firstRangeCheck firstRowBlockCheck 98 8 = true := firstRangeCheck_join firstRowBlockCheck 98 7 1 firstPortEnumRange98_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum105)
#print axioms firstPortEnumRange98_8

theorem firstPortEnumRange98_9 : firstRangeCheck firstRowBlockCheck 98 9 = true := firstRangeCheck_join firstRowBlockCheck 98 8 1 firstPortEnumRange98_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum106)
#print axioms firstPortEnumRange98_9

theorem firstPortEnumRange98_10 : firstRangeCheck firstRowBlockCheck 98 10 = true := firstRangeCheck_join firstRowBlockCheck 98 9 1 firstPortEnumRange98_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum107)
#print axioms firstPortEnumRange98_10

theorem firstPortEnumRange98_11 : firstRangeCheck firstRowBlockCheck 98 11 = true := firstRangeCheck_join firstRowBlockCheck 98 10 1 firstPortEnumRange98_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum108)
#print axioms firstPortEnumRange98_11

theorem firstPortEnumRange98_12 : firstRangeCheck firstRowBlockCheck 98 12 = true := firstRangeCheck_join firstRowBlockCheck 98 11 1 firstPortEnumRange98_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum109)
#print axioms firstPortEnumRange98_12

theorem firstPortEnumRange98_13 : firstRangeCheck firstRowBlockCheck 98 13 = true := firstRangeCheck_join firstRowBlockCheck 98 12 1 firstPortEnumRange98_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum110)
#print axioms firstPortEnumRange98_13

theorem firstPortEnumRange98_14 : firstRangeCheck firstRowBlockCheck 98 14 = true := firstRangeCheck_join firstRowBlockCheck 98 13 1 firstPortEnumRange98_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum111)
#print axioms firstPortEnumRange98_14

theorem firstRowBlockChunk7 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 7 + j)) = true := firstPortEnumRange98_14


end Conjectures.Erdos.P931.FourThree
