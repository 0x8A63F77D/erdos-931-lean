module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum112
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum113
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum114
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum115
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum116
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum117
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum118
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum119
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum120
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum121
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum122
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum123
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum124
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum125

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange112_1 : firstRangeCheck firstRowBlockCheck 112 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum112
#print axioms firstPortEnumRange112_1

theorem firstPortEnumRange112_2 : firstRangeCheck firstRowBlockCheck 112 2 = true := firstRangeCheck_join firstRowBlockCheck 112 1 1 firstPortEnumRange112_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum113)
#print axioms firstPortEnumRange112_2

theorem firstPortEnumRange112_3 : firstRangeCheck firstRowBlockCheck 112 3 = true := firstRangeCheck_join firstRowBlockCheck 112 2 1 firstPortEnumRange112_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum114)
#print axioms firstPortEnumRange112_3

theorem firstPortEnumRange112_4 : firstRangeCheck firstRowBlockCheck 112 4 = true := firstRangeCheck_join firstRowBlockCheck 112 3 1 firstPortEnumRange112_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum115)
#print axioms firstPortEnumRange112_4

theorem firstPortEnumRange112_5 : firstRangeCheck firstRowBlockCheck 112 5 = true := firstRangeCheck_join firstRowBlockCheck 112 4 1 firstPortEnumRange112_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum116)
#print axioms firstPortEnumRange112_5

theorem firstPortEnumRange112_6 : firstRangeCheck firstRowBlockCheck 112 6 = true := firstRangeCheck_join firstRowBlockCheck 112 5 1 firstPortEnumRange112_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum117)
#print axioms firstPortEnumRange112_6

theorem firstPortEnumRange112_7 : firstRangeCheck firstRowBlockCheck 112 7 = true := firstRangeCheck_join firstRowBlockCheck 112 6 1 firstPortEnumRange112_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum118)
#print axioms firstPortEnumRange112_7

theorem firstPortEnumRange112_8 : firstRangeCheck firstRowBlockCheck 112 8 = true := firstRangeCheck_join firstRowBlockCheck 112 7 1 firstPortEnumRange112_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum119)
#print axioms firstPortEnumRange112_8

theorem firstPortEnumRange112_9 : firstRangeCheck firstRowBlockCheck 112 9 = true := firstRangeCheck_join firstRowBlockCheck 112 8 1 firstPortEnumRange112_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum120)
#print axioms firstPortEnumRange112_9

theorem firstPortEnumRange112_10 : firstRangeCheck firstRowBlockCheck 112 10 = true := firstRangeCheck_join firstRowBlockCheck 112 9 1 firstPortEnumRange112_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum121)
#print axioms firstPortEnumRange112_10

theorem firstPortEnumRange112_11 : firstRangeCheck firstRowBlockCheck 112 11 = true := firstRangeCheck_join firstRowBlockCheck 112 10 1 firstPortEnumRange112_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum122)
#print axioms firstPortEnumRange112_11

theorem firstPortEnumRange112_12 : firstRangeCheck firstRowBlockCheck 112 12 = true := firstRangeCheck_join firstRowBlockCheck 112 11 1 firstPortEnumRange112_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum123)
#print axioms firstPortEnumRange112_12

theorem firstPortEnumRange112_13 : firstRangeCheck firstRowBlockCheck 112 13 = true := firstRangeCheck_join firstRowBlockCheck 112 12 1 firstPortEnumRange112_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum124)
#print axioms firstPortEnumRange112_13

theorem firstPortEnumRange112_14 : firstRangeCheck firstRowBlockCheck 112 14 = true := firstRangeCheck_join firstRowBlockCheck 112 13 1 firstPortEnumRange112_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum125)
#print axioms firstPortEnumRange112_14

theorem firstRowBlockChunk8 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 8 + j)) = true := firstPortEnumRange112_14


end Conjectures.Erdos.P931.FourThree
