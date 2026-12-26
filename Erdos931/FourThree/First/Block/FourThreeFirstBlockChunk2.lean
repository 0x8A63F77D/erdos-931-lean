module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart28
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart33
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart38

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk2Prefix2 : firstRangeCheck firstBlockOk 28 2 = true :=
  firstRangeCheck_join firstBlockOk 28 1 1 firstBlockOne28 firstBlockOne29

theorem firstBlockChunk2Prefix3 : firstRangeCheck firstBlockOk 28 3 = true :=
  firstRangeCheck_join firstBlockOk 28 2 1 firstBlockChunk2Prefix2 firstBlockOne30

theorem firstBlockChunk2Prefix4 : firstRangeCheck firstBlockOk 28 4 = true :=
  firstRangeCheck_join firstBlockOk 28 3 1 firstBlockChunk2Prefix3 firstBlockOne31

theorem firstBlockChunk2Prefix5 : firstRangeCheck firstBlockOk 28 5 = true :=
  firstRangeCheck_join firstBlockOk 28 4 1 firstBlockChunk2Prefix4 firstBlockOne32

theorem firstBlockChunk2Prefix6 : firstRangeCheck firstBlockOk 28 6 = true :=
  firstRangeCheck_join firstBlockOk 28 5 1 firstBlockChunk2Prefix5 firstBlockOne33

theorem firstBlockChunk2Prefix7 : firstRangeCheck firstBlockOk 28 7 = true :=
  firstRangeCheck_join firstBlockOk 28 6 1 firstBlockChunk2Prefix6 firstBlockOne34

theorem firstBlockChunk2Prefix8 : firstRangeCheck firstBlockOk 28 8 = true :=
  firstRangeCheck_join firstBlockOk 28 7 1 firstBlockChunk2Prefix7 firstBlockOne35

theorem firstBlockChunk2Prefix9 : firstRangeCheck firstBlockOk 28 9 = true :=
  firstRangeCheck_join firstBlockOk 28 8 1 firstBlockChunk2Prefix8 firstBlockOne36

theorem firstBlockChunk2Prefix10 : firstRangeCheck firstBlockOk 28 10 = true :=
  firstRangeCheck_join firstBlockOk 28 9 1 firstBlockChunk2Prefix9 firstBlockOne37

theorem firstBlockChunk2Prefix11 : firstRangeCheck firstBlockOk 28 11 = true :=
  firstRangeCheck_join firstBlockOk 28 10 1 firstBlockChunk2Prefix10 firstBlockOne38

theorem firstBlockChunk2Prefix12 : firstRangeCheck firstBlockOk 28 12 = true :=
  firstRangeCheck_join firstBlockOk 28 11 1 firstBlockChunk2Prefix11 firstBlockOne39

theorem firstBlockChunk2Prefix13 : firstRangeCheck firstBlockOk 28 13 = true :=
  firstRangeCheck_join firstBlockOk 28 12 1 firstBlockChunk2Prefix12 firstBlockOne40

theorem firstBlockChunk2 : firstRangeCheck firstBlockOk 28 14 = true :=
  firstRangeCheck_join firstBlockOk 28 13 1 firstBlockChunk2Prefix13 firstBlockOne41

#print axioms firstBlockChunk2

end Conjectures.Erdos.P931.FourThree
