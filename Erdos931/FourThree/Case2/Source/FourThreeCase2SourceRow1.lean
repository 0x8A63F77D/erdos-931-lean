module
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum14
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum15
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum16
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum17
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum18
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum19
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum20
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum21
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum22
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum23
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum24
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum25
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum26
public import Erdos931.FourThree.Case2.PortEnum.FourThreeCase2PortEnum27

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortEnumRange14_1 : case2RangeCheck case2RowBlockCheck 14 1 = true := by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum14
#print axioms case2PortEnumRange14_1

theorem case2PortEnumRange14_2 : case2RangeCheck case2RowBlockCheck 14 2 = true := case2RangeCheck_join case2RowBlockCheck 14 1 1 case2PortEnumRange14_1 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum15)
#print axioms case2PortEnumRange14_2

theorem case2PortEnumRange14_3 : case2RangeCheck case2RowBlockCheck 14 3 = true := case2RangeCheck_join case2RowBlockCheck 14 2 1 case2PortEnumRange14_2 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum16)
#print axioms case2PortEnumRange14_3

theorem case2PortEnumRange14_4 : case2RangeCheck case2RowBlockCheck 14 4 = true := case2RangeCheck_join case2RowBlockCheck 14 3 1 case2PortEnumRange14_3 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum17)
#print axioms case2PortEnumRange14_4

theorem case2PortEnumRange14_5 : case2RangeCheck case2RowBlockCheck 14 5 = true := case2RangeCheck_join case2RowBlockCheck 14 4 1 case2PortEnumRange14_4 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum18)
#print axioms case2PortEnumRange14_5

theorem case2PortEnumRange14_6 : case2RangeCheck case2RowBlockCheck 14 6 = true := case2RangeCheck_join case2RowBlockCheck 14 5 1 case2PortEnumRange14_5 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum19)
#print axioms case2PortEnumRange14_6

theorem case2PortEnumRange14_7 : case2RangeCheck case2RowBlockCheck 14 7 = true := case2RangeCheck_join case2RowBlockCheck 14 6 1 case2PortEnumRange14_6 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum20)
#print axioms case2PortEnumRange14_7

theorem case2PortEnumRange14_8 : case2RangeCheck case2RowBlockCheck 14 8 = true := case2RangeCheck_join case2RowBlockCheck 14 7 1 case2PortEnumRange14_7 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum21)
#print axioms case2PortEnumRange14_8

theorem case2PortEnumRange14_9 : case2RangeCheck case2RowBlockCheck 14 9 = true := case2RangeCheck_join case2RowBlockCheck 14 8 1 case2PortEnumRange14_8 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum22)
#print axioms case2PortEnumRange14_9

theorem case2PortEnumRange14_10 : case2RangeCheck case2RowBlockCheck 14 10 = true := case2RangeCheck_join case2RowBlockCheck 14 9 1 case2PortEnumRange14_9 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum23)
#print axioms case2PortEnumRange14_10

theorem case2PortEnumRange14_11 : case2RangeCheck case2RowBlockCheck 14 11 = true := case2RangeCheck_join case2RowBlockCheck 14 10 1 case2PortEnumRange14_10 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum24)
#print axioms case2PortEnumRange14_11

theorem case2PortEnumRange14_12 : case2RangeCheck case2RowBlockCheck 14 12 = true := case2RangeCheck_join case2RowBlockCheck 14 11 1 case2PortEnumRange14_11 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum25)
#print axioms case2PortEnumRange14_12

theorem case2PortEnumRange14_13 : case2RangeCheck case2RowBlockCheck 14 13 = true := case2RangeCheck_join case2RowBlockCheck 14 12 1 case2PortEnumRange14_12 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum26)
#print axioms case2PortEnumRange14_13

theorem case2PortEnumRange14_14 : case2RangeCheck case2RowBlockCheck 14 14 = true := case2RangeCheck_join case2RowBlockCheck 14 13 1 case2PortEnumRange14_13 (by simpa only [case2RangeCheck, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero] using case2Enum27)
#print axioms case2PortEnumRange14_14

theorem case2RowBlockChunk1 :
    (List.range 14).all (fun j => case2RowBlockCheck (14 + j)) = true := case2PortEnumRange14_14


end Conjectures.Erdos.P931.FourThree
