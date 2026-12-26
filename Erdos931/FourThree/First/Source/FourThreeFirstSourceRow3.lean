module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum42
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum43
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum44
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum45
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum46
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum47
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum48
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum49
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum50
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum51
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum52
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum53
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum54
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum55

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange42_1 : firstRangeCheck firstRowBlockCheck 42 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum42
#print axioms firstPortEnumRange42_1

theorem firstPortEnumRange42_2 : firstRangeCheck firstRowBlockCheck 42 2 = true := firstRangeCheck_join firstRowBlockCheck 42 1 1 firstPortEnumRange42_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum43)
#print axioms firstPortEnumRange42_2

theorem firstPortEnumRange42_3 : firstRangeCheck firstRowBlockCheck 42 3 = true := firstRangeCheck_join firstRowBlockCheck 42 2 1 firstPortEnumRange42_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum44)
#print axioms firstPortEnumRange42_3

theorem firstPortEnumRange42_4 : firstRangeCheck firstRowBlockCheck 42 4 = true := firstRangeCheck_join firstRowBlockCheck 42 3 1 firstPortEnumRange42_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum45)
#print axioms firstPortEnumRange42_4

theorem firstPortEnumRange42_5 : firstRangeCheck firstRowBlockCheck 42 5 = true := firstRangeCheck_join firstRowBlockCheck 42 4 1 firstPortEnumRange42_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum46)
#print axioms firstPortEnumRange42_5

theorem firstPortEnumRange42_6 : firstRangeCheck firstRowBlockCheck 42 6 = true := firstRangeCheck_join firstRowBlockCheck 42 5 1 firstPortEnumRange42_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum47)
#print axioms firstPortEnumRange42_6

theorem firstPortEnumRange42_7 : firstRangeCheck firstRowBlockCheck 42 7 = true := firstRangeCheck_join firstRowBlockCheck 42 6 1 firstPortEnumRange42_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum48)
#print axioms firstPortEnumRange42_7

theorem firstPortEnumRange42_8 : firstRangeCheck firstRowBlockCheck 42 8 = true := firstRangeCheck_join firstRowBlockCheck 42 7 1 firstPortEnumRange42_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum49)
#print axioms firstPortEnumRange42_8

theorem firstPortEnumRange42_9 : firstRangeCheck firstRowBlockCheck 42 9 = true := firstRangeCheck_join firstRowBlockCheck 42 8 1 firstPortEnumRange42_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum50)
#print axioms firstPortEnumRange42_9

theorem firstPortEnumRange42_10 : firstRangeCheck firstRowBlockCheck 42 10 = true := firstRangeCheck_join firstRowBlockCheck 42 9 1 firstPortEnumRange42_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum51)
#print axioms firstPortEnumRange42_10

theorem firstPortEnumRange42_11 : firstRangeCheck firstRowBlockCheck 42 11 = true := firstRangeCheck_join firstRowBlockCheck 42 10 1 firstPortEnumRange42_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum52)
#print axioms firstPortEnumRange42_11

theorem firstPortEnumRange42_12 : firstRangeCheck firstRowBlockCheck 42 12 = true := firstRangeCheck_join firstRowBlockCheck 42 11 1 firstPortEnumRange42_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum53)
#print axioms firstPortEnumRange42_12

theorem firstPortEnumRange42_13 : firstRangeCheck firstRowBlockCheck 42 13 = true := firstRangeCheck_join firstRowBlockCheck 42 12 1 firstPortEnumRange42_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum54)
#print axioms firstPortEnumRange42_13

theorem firstPortEnumRange42_14 : firstRangeCheck firstRowBlockCheck 42 14 = true := firstRangeCheck_join firstRowBlockCheck 42 13 1 firstPortEnumRange42_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum55)
#print axioms firstPortEnumRange42_14

theorem firstRowBlockChunk3 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 3 + j)) = true := firstPortEnumRange42_14


end Conjectures.Erdos.P931.FourThree
