module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum56
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum57
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum58
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum59
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum60
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum61
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum62
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum63
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum64
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum65
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum66
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum67
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum68
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum69

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange56_1 : firstRangeCheck firstRowBlockCheck 56 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum56
#print axioms firstPortEnumRange56_1

theorem firstPortEnumRange56_2 : firstRangeCheck firstRowBlockCheck 56 2 = true := firstRangeCheck_join firstRowBlockCheck 56 1 1 firstPortEnumRange56_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum57)
#print axioms firstPortEnumRange56_2

theorem firstPortEnumRange56_3 : firstRangeCheck firstRowBlockCheck 56 3 = true := firstRangeCheck_join firstRowBlockCheck 56 2 1 firstPortEnumRange56_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum58)
#print axioms firstPortEnumRange56_3

theorem firstPortEnumRange56_4 : firstRangeCheck firstRowBlockCheck 56 4 = true := firstRangeCheck_join firstRowBlockCheck 56 3 1 firstPortEnumRange56_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum59)
#print axioms firstPortEnumRange56_4

theorem firstPortEnumRange56_5 : firstRangeCheck firstRowBlockCheck 56 5 = true := firstRangeCheck_join firstRowBlockCheck 56 4 1 firstPortEnumRange56_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum60)
#print axioms firstPortEnumRange56_5

theorem firstPortEnumRange56_6 : firstRangeCheck firstRowBlockCheck 56 6 = true := firstRangeCheck_join firstRowBlockCheck 56 5 1 firstPortEnumRange56_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum61)
#print axioms firstPortEnumRange56_6

theorem firstPortEnumRange56_7 : firstRangeCheck firstRowBlockCheck 56 7 = true := firstRangeCheck_join firstRowBlockCheck 56 6 1 firstPortEnumRange56_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum62)
#print axioms firstPortEnumRange56_7

theorem firstPortEnumRange56_8 : firstRangeCheck firstRowBlockCheck 56 8 = true := firstRangeCheck_join firstRowBlockCheck 56 7 1 firstPortEnumRange56_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum63)
#print axioms firstPortEnumRange56_8

theorem firstPortEnumRange56_9 : firstRangeCheck firstRowBlockCheck 56 9 = true := firstRangeCheck_join firstRowBlockCheck 56 8 1 firstPortEnumRange56_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum64)
#print axioms firstPortEnumRange56_9

theorem firstPortEnumRange56_10 : firstRangeCheck firstRowBlockCheck 56 10 = true := firstRangeCheck_join firstRowBlockCheck 56 9 1 firstPortEnumRange56_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum65)
#print axioms firstPortEnumRange56_10

theorem firstPortEnumRange56_11 : firstRangeCheck firstRowBlockCheck 56 11 = true := firstRangeCheck_join firstRowBlockCheck 56 10 1 firstPortEnumRange56_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum66)
#print axioms firstPortEnumRange56_11

theorem firstPortEnumRange56_12 : firstRangeCheck firstRowBlockCheck 56 12 = true := firstRangeCheck_join firstRowBlockCheck 56 11 1 firstPortEnumRange56_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum67)
#print axioms firstPortEnumRange56_12

theorem firstPortEnumRange56_13 : firstRangeCheck firstRowBlockCheck 56 13 = true := firstRangeCheck_join firstRowBlockCheck 56 12 1 firstPortEnumRange56_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum68)
#print axioms firstPortEnumRange56_13

theorem firstPortEnumRange56_14 : firstRangeCheck firstRowBlockCheck 56 14 = true := firstRangeCheck_join firstRowBlockCheck 56 13 1 firstPortEnumRange56_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum69)
#print axioms firstPortEnumRange56_14

theorem firstRowBlockChunk4 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 4 + j)) = true := firstPortEnumRange56_14


end Conjectures.Erdos.P931.FourThree
