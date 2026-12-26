module
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum14
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum15
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum16
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum17
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum18
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum19
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum20
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum21
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum22
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum23
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum24
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum25
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum26
public import Erdos931.FourThree.First.PortEnum.FourThreeFirstPortEnum27

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortEnumRange14_1 : firstRangeCheck firstRowBlockCheck 14 1 = true := by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum14
#print axioms firstPortEnumRange14_1

theorem firstPortEnumRange14_2 : firstRangeCheck firstRowBlockCheck 14 2 = true := firstRangeCheck_join firstRowBlockCheck 14 1 1 firstPortEnumRange14_1 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum15)
#print axioms firstPortEnumRange14_2

theorem firstPortEnumRange14_3 : firstRangeCheck firstRowBlockCheck 14 3 = true := firstRangeCheck_join firstRowBlockCheck 14 2 1 firstPortEnumRange14_2 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum16)
#print axioms firstPortEnumRange14_3

theorem firstPortEnumRange14_4 : firstRangeCheck firstRowBlockCheck 14 4 = true := firstRangeCheck_join firstRowBlockCheck 14 3 1 firstPortEnumRange14_3 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum17)
#print axioms firstPortEnumRange14_4

theorem firstPortEnumRange14_5 : firstRangeCheck firstRowBlockCheck 14 5 = true := firstRangeCheck_join firstRowBlockCheck 14 4 1 firstPortEnumRange14_4 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum18)
#print axioms firstPortEnumRange14_5

theorem firstPortEnumRange14_6 : firstRangeCheck firstRowBlockCheck 14 6 = true := firstRangeCheck_join firstRowBlockCheck 14 5 1 firstPortEnumRange14_5 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum19)
#print axioms firstPortEnumRange14_6

theorem firstPortEnumRange14_7 : firstRangeCheck firstRowBlockCheck 14 7 = true := firstRangeCheck_join firstRowBlockCheck 14 6 1 firstPortEnumRange14_6 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum20)
#print axioms firstPortEnumRange14_7

theorem firstPortEnumRange14_8 : firstRangeCheck firstRowBlockCheck 14 8 = true := firstRangeCheck_join firstRowBlockCheck 14 7 1 firstPortEnumRange14_7 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum21)
#print axioms firstPortEnumRange14_8

theorem firstPortEnumRange14_9 : firstRangeCheck firstRowBlockCheck 14 9 = true := firstRangeCheck_join firstRowBlockCheck 14 8 1 firstPortEnumRange14_8 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum22)
#print axioms firstPortEnumRange14_9

theorem firstPortEnumRange14_10 : firstRangeCheck firstRowBlockCheck 14 10 = true := firstRangeCheck_join firstRowBlockCheck 14 9 1 firstPortEnumRange14_9 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum23)
#print axioms firstPortEnumRange14_10

theorem firstPortEnumRange14_11 : firstRangeCheck firstRowBlockCheck 14 11 = true := firstRangeCheck_join firstRowBlockCheck 14 10 1 firstPortEnumRange14_10 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum24)
#print axioms firstPortEnumRange14_11

theorem firstPortEnumRange14_12 : firstRangeCheck firstRowBlockCheck 14 12 = true := firstRangeCheck_join firstRowBlockCheck 14 11 1 firstPortEnumRange14_11 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum25)
#print axioms firstPortEnumRange14_12

theorem firstPortEnumRange14_13 : firstRangeCheck firstRowBlockCheck 14 13 = true := firstRangeCheck_join firstRowBlockCheck 14 12 1 firstPortEnumRange14_12 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum26)
#print axioms firstPortEnumRange14_13

theorem firstPortEnumRange14_14 : firstRangeCheck firstRowBlockCheck 14 14 = true := firstRangeCheck_join firstRowBlockCheck 14 13 1 firstPortEnumRange14_13 (by simpa only [firstRangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using firstEnum27)
#print axioms firstPortEnumRange14_14

theorem firstRowBlockChunk1 :
    (List.range 14).all (fun j => firstRowBlockCheck (14 * 1 + j)) = true := firstPortEnumRange14_14


end Conjectures.Erdos.P931.FourThree
