module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum0
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum1
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum2
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum3
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum4
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum5
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum6
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum7
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum8
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum9
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum10
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum11
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum12
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum13

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange0_1 : firstRangeCheck firstRowBlockCheck 0 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum0
#print axioms firstPortEnumRange0_1

theorem firstPortEnumRange0_2 : firstRangeCheck firstRowBlockCheck 0 2 = true := firstRangeCheck_join firstRowBlockCheck 0 1 1 firstPortEnumRange0_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum1)
#print axioms firstPortEnumRange0_2

theorem firstPortEnumRange0_3 : firstRangeCheck firstRowBlockCheck 0 3 = true := firstRangeCheck_join firstRowBlockCheck 0 2 1 firstPortEnumRange0_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum2)
#print axioms firstPortEnumRange0_3

theorem firstPortEnumRange0_4 : firstRangeCheck firstRowBlockCheck 0 4 = true := firstRangeCheck_join firstRowBlockCheck 0 3 1 firstPortEnumRange0_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum3)
#print axioms firstPortEnumRange0_4

theorem firstPortEnumRange0_5 : firstRangeCheck firstRowBlockCheck 0 5 = true := firstRangeCheck_join firstRowBlockCheck 0 4 1 firstPortEnumRange0_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum4)
#print axioms firstPortEnumRange0_5

theorem firstPortEnumRange0_6 : firstRangeCheck firstRowBlockCheck 0 6 = true := firstRangeCheck_join firstRowBlockCheck 0 5 1 firstPortEnumRange0_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum5)
#print axioms firstPortEnumRange0_6

theorem firstPortEnumRange0_7 : firstRangeCheck firstRowBlockCheck 0 7 = true := firstRangeCheck_join firstRowBlockCheck 0 6 1 firstPortEnumRange0_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum6)
#print axioms firstPortEnumRange0_7

theorem firstPortEnumRange0_8 : firstRangeCheck firstRowBlockCheck 0 8 = true := firstRangeCheck_join firstRowBlockCheck 0 7 1 firstPortEnumRange0_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum7)
#print axioms firstPortEnumRange0_8

theorem firstPortEnumRange0_9 : firstRangeCheck firstRowBlockCheck 0 9 = true := firstRangeCheck_join firstRowBlockCheck 0 8 1 firstPortEnumRange0_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum8)
#print axioms firstPortEnumRange0_9

theorem firstPortEnumRange0_10 : firstRangeCheck firstRowBlockCheck 0 10 = true := firstRangeCheck_join firstRowBlockCheck 0 9 1 firstPortEnumRange0_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum9)
#print axioms firstPortEnumRange0_10

theorem firstPortEnumRange0_11 : firstRangeCheck firstRowBlockCheck 0 11 = true := firstRangeCheck_join firstRowBlockCheck 0 10 1 firstPortEnumRange0_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum10)
#print axioms firstPortEnumRange0_11

theorem firstPortEnumRange0_12 : firstRangeCheck firstRowBlockCheck 0 12 = true := firstRangeCheck_join firstRowBlockCheck 0 11 1 firstPortEnumRange0_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum11)
#print axioms firstPortEnumRange0_12

theorem firstPortEnumRange0_13 : firstRangeCheck firstRowBlockCheck 0 13 = true := firstRangeCheck_join firstRowBlockCheck 0 12 1 firstPortEnumRange0_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum12)
#print axioms firstPortEnumRange0_13

theorem firstPortEnumRange0_14 : firstRangeCheck firstRowBlockCheck 0 14 = true := firstRangeCheck_join firstRowBlockCheck 0 13 1 firstPortEnumRange0_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum13)
#print axioms firstPortEnumRange0_14

theorem firstRowBlockChunk0 :
    (List.range 14).all (fun j => firstRowBlockCheck (j)) = true := by simpa only [firstRangeCheck, Nat.zero_add] using firstPortEnumRange0_14


end Conjectures.Erdos.P931.FourThree
