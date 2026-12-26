module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum28
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum29
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum30
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum31
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum32
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum33
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum34
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum35
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum36
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum37
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum38
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum39
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum40
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum41

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange28_1 : firstRangeCheck firstRowBlockCheck 28 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum28
#print axioms firstPortEnumRange28_1

theorem firstPortEnumRange28_2 : firstRangeCheck firstRowBlockCheck 28 2 = true := firstRangeCheck_join firstRowBlockCheck 28 1 1 firstPortEnumRange28_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum29)
#print axioms firstPortEnumRange28_2

theorem firstPortEnumRange28_3 : firstRangeCheck firstRowBlockCheck 28 3 = true := firstRangeCheck_join firstRowBlockCheck 28 2 1 firstPortEnumRange28_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum30)
#print axioms firstPortEnumRange28_3

theorem firstPortEnumRange28_4 : firstRangeCheck firstRowBlockCheck 28 4 = true := firstRangeCheck_join firstRowBlockCheck 28 3 1 firstPortEnumRange28_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum31)
#print axioms firstPortEnumRange28_4

theorem firstPortEnumRange28_5 : firstRangeCheck firstRowBlockCheck 28 5 = true := firstRangeCheck_join firstRowBlockCheck 28 4 1 firstPortEnumRange28_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum32)
#print axioms firstPortEnumRange28_5

theorem firstPortEnumRange28_6 : firstRangeCheck firstRowBlockCheck 28 6 = true := firstRangeCheck_join firstRowBlockCheck 28 5 1 firstPortEnumRange28_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum33)
#print axioms firstPortEnumRange28_6

theorem firstPortEnumRange28_7 : firstRangeCheck firstRowBlockCheck 28 7 = true := firstRangeCheck_join firstRowBlockCheck 28 6 1 firstPortEnumRange28_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum34)
#print axioms firstPortEnumRange28_7

theorem firstPortEnumRange28_8 : firstRangeCheck firstRowBlockCheck 28 8 = true := firstRangeCheck_join firstRowBlockCheck 28 7 1 firstPortEnumRange28_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum35)
#print axioms firstPortEnumRange28_8

theorem firstPortEnumRange28_9 : firstRangeCheck firstRowBlockCheck 28 9 = true := firstRangeCheck_join firstRowBlockCheck 28 8 1 firstPortEnumRange28_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum36)
#print axioms firstPortEnumRange28_9

theorem firstPortEnumRange28_10 : firstRangeCheck firstRowBlockCheck 28 10 = true := firstRangeCheck_join firstRowBlockCheck 28 9 1 firstPortEnumRange28_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum37)
#print axioms firstPortEnumRange28_10

theorem firstPortEnumRange28_11 : firstRangeCheck firstRowBlockCheck 28 11 = true := firstRangeCheck_join firstRowBlockCheck 28 10 1 firstPortEnumRange28_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum38)
#print axioms firstPortEnumRange28_11

theorem firstPortEnumRange28_12 : firstRangeCheck firstRowBlockCheck 28 12 = true := firstRangeCheck_join firstRowBlockCheck 28 11 1 firstPortEnumRange28_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum39)
#print axioms firstPortEnumRange28_12

theorem firstPortEnumRange28_13 : firstRangeCheck firstRowBlockCheck 28 13 = true := firstRangeCheck_join firstRowBlockCheck 28 12 1 firstPortEnumRange28_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum40)
#print axioms firstPortEnumRange28_13

theorem firstPortEnumRange28_14 : firstRangeCheck firstRowBlockCheck 28 14 = true := firstRangeCheck_join firstRowBlockCheck 28 13 1 firstPortEnumRange28_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum41)
#print axioms firstPortEnumRange28_14

theorem firstRowBlockChunk2 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 2 + j)) = true := firstPortEnumRange28_14


end Conjectures.Erdos.P931.FourThree
