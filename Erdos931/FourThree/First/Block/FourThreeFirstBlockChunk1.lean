module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart14
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart19
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart24

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk1Prefix2 : firstRangeCheck firstBlockOk 14 2 = true :=
  firstRangeCheck_join firstBlockOk 14 1 1 firstBlockOne14 firstBlockOne15

theorem firstBlockChunk1Prefix3 : firstRangeCheck firstBlockOk 14 3 = true :=
  firstRangeCheck_join firstBlockOk 14 2 1 firstBlockChunk1Prefix2 firstBlockOne16

theorem firstBlockChunk1Prefix4 : firstRangeCheck firstBlockOk 14 4 = true :=
  firstRangeCheck_join firstBlockOk 14 3 1 firstBlockChunk1Prefix3 firstBlockOne17

theorem firstBlockChunk1Prefix5 : firstRangeCheck firstBlockOk 14 5 = true :=
  firstRangeCheck_join firstBlockOk 14 4 1 firstBlockChunk1Prefix4 firstBlockOne18

theorem firstBlockChunk1Prefix6 : firstRangeCheck firstBlockOk 14 6 = true :=
  firstRangeCheck_join firstBlockOk 14 5 1 firstBlockChunk1Prefix5 firstBlockOne19

theorem firstBlockChunk1Prefix7 : firstRangeCheck firstBlockOk 14 7 = true :=
  firstRangeCheck_join firstBlockOk 14 6 1 firstBlockChunk1Prefix6 firstBlockOne20

theorem firstBlockChunk1Prefix8 : firstRangeCheck firstBlockOk 14 8 = true :=
  firstRangeCheck_join firstBlockOk 14 7 1 firstBlockChunk1Prefix7 firstBlockOne21

theorem firstBlockChunk1Prefix9 : firstRangeCheck firstBlockOk 14 9 = true :=
  firstRangeCheck_join firstBlockOk 14 8 1 firstBlockChunk1Prefix8 firstBlockOne22

theorem firstBlockChunk1Prefix10 : firstRangeCheck firstBlockOk 14 10 = true :=
  firstRangeCheck_join firstBlockOk 14 9 1 firstBlockChunk1Prefix9 firstBlockOne23

theorem firstBlockChunk1Prefix11 : firstRangeCheck firstBlockOk 14 11 = true :=
  firstRangeCheck_join firstBlockOk 14 10 1 firstBlockChunk1Prefix10 firstBlockOne24

theorem firstBlockChunk1Prefix12 : firstRangeCheck firstBlockOk 14 12 = true :=
  firstRangeCheck_join firstBlockOk 14 11 1 firstBlockChunk1Prefix11 firstBlockOne25

theorem firstBlockChunk1Prefix13 : firstRangeCheck firstBlockOk 14 13 = true :=
  firstRangeCheck_join firstBlockOk 14 12 1 firstBlockChunk1Prefix12 firstBlockOne26

theorem firstBlockChunk1 : firstRangeCheck firstBlockOk 14 14 = true :=
  firstRangeCheck_join firstBlockOk 14 13 1 firstBlockChunk1Prefix13 firstBlockOne27

#print axioms firstBlockChunk1

end Conjectures.Erdos.P931.FourThree
