module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum70
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum71
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum72
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum73
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum74
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum75
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum76
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum77
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum78
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum79
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum80
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum81
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum82
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum83

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange70_1 : firstRangeCheck firstRowBlockCheck 70 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum70
#print axioms firstPortEnumRange70_1

theorem firstPortEnumRange70_2 : firstRangeCheck firstRowBlockCheck 70 2 = true := firstRangeCheck_join firstRowBlockCheck 70 1 1 firstPortEnumRange70_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum71)
#print axioms firstPortEnumRange70_2

theorem firstPortEnumRange70_3 : firstRangeCheck firstRowBlockCheck 70 3 = true := firstRangeCheck_join firstRowBlockCheck 70 2 1 firstPortEnumRange70_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum72)
#print axioms firstPortEnumRange70_3

theorem firstPortEnumRange70_4 : firstRangeCheck firstRowBlockCheck 70 4 = true := firstRangeCheck_join firstRowBlockCheck 70 3 1 firstPortEnumRange70_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum73)
#print axioms firstPortEnumRange70_4

theorem firstPortEnumRange70_5 : firstRangeCheck firstRowBlockCheck 70 5 = true := firstRangeCheck_join firstRowBlockCheck 70 4 1 firstPortEnumRange70_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum74)
#print axioms firstPortEnumRange70_5

theorem firstPortEnumRange70_6 : firstRangeCheck firstRowBlockCheck 70 6 = true := firstRangeCheck_join firstRowBlockCheck 70 5 1 firstPortEnumRange70_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum75)
#print axioms firstPortEnumRange70_6

theorem firstPortEnumRange70_7 : firstRangeCheck firstRowBlockCheck 70 7 = true := firstRangeCheck_join firstRowBlockCheck 70 6 1 firstPortEnumRange70_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum76)
#print axioms firstPortEnumRange70_7

theorem firstPortEnumRange70_8 : firstRangeCheck firstRowBlockCheck 70 8 = true := firstRangeCheck_join firstRowBlockCheck 70 7 1 firstPortEnumRange70_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum77)
#print axioms firstPortEnumRange70_8

theorem firstPortEnumRange70_9 : firstRangeCheck firstRowBlockCheck 70 9 = true := firstRangeCheck_join firstRowBlockCheck 70 8 1 firstPortEnumRange70_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum78)
#print axioms firstPortEnumRange70_9

theorem firstPortEnumRange70_10 : firstRangeCheck firstRowBlockCheck 70 10 = true := firstRangeCheck_join firstRowBlockCheck 70 9 1 firstPortEnumRange70_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum79)
#print axioms firstPortEnumRange70_10

theorem firstPortEnumRange70_11 : firstRangeCheck firstRowBlockCheck 70 11 = true := firstRangeCheck_join firstRowBlockCheck 70 10 1 firstPortEnumRange70_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum80)
#print axioms firstPortEnumRange70_11

theorem firstPortEnumRange70_12 : firstRangeCheck firstRowBlockCheck 70 12 = true := firstRangeCheck_join firstRowBlockCheck 70 11 1 firstPortEnumRange70_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum81)
#print axioms firstPortEnumRange70_12

theorem firstPortEnumRange70_13 : firstRangeCheck firstRowBlockCheck 70 13 = true := firstRangeCheck_join firstRowBlockCheck 70 12 1 firstPortEnumRange70_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum82)
#print axioms firstPortEnumRange70_13

theorem firstPortEnumRange70_14 : firstRangeCheck firstRowBlockCheck 70 14 = true := firstRangeCheck_join firstRowBlockCheck 70 13 1 firstPortEnumRange70_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum83)
#print axioms firstPortEnumRange70_14

theorem firstRowBlockChunk5 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 5 + j)) = true := firstPortEnumRange70_14


end Conjectures.Erdos.P931.FourThree
