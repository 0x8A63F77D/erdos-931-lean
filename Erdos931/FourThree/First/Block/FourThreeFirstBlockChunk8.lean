module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart112
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart117
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart122

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk8Prefix2 : firstRangeCheck firstBlockOk 112 2 = true :=
  firstRangeCheck_join firstBlockOk 112 1 1 firstBlockOne112 firstBlockOne113

theorem firstBlockChunk8Prefix3 : firstRangeCheck firstBlockOk 112 3 = true :=
  firstRangeCheck_join firstBlockOk 112 2 1 firstBlockChunk8Prefix2 firstBlockOne114

theorem firstBlockChunk8Prefix4 : firstRangeCheck firstBlockOk 112 4 = true :=
  firstRangeCheck_join firstBlockOk 112 3 1 firstBlockChunk8Prefix3 firstBlockOne115

theorem firstBlockChunk8Prefix5 : firstRangeCheck firstBlockOk 112 5 = true :=
  firstRangeCheck_join firstBlockOk 112 4 1 firstBlockChunk8Prefix4 firstBlockOne116

theorem firstBlockChunk8Prefix6 : firstRangeCheck firstBlockOk 112 6 = true :=
  firstRangeCheck_join firstBlockOk 112 5 1 firstBlockChunk8Prefix5 firstBlockOne117

theorem firstBlockChunk8Prefix7 : firstRangeCheck firstBlockOk 112 7 = true :=
  firstRangeCheck_join firstBlockOk 112 6 1 firstBlockChunk8Prefix6 firstBlockOne118

theorem firstBlockChunk8Prefix8 : firstRangeCheck firstBlockOk 112 8 = true :=
  firstRangeCheck_join firstBlockOk 112 7 1 firstBlockChunk8Prefix7 firstBlockOne119

theorem firstBlockChunk8Prefix9 : firstRangeCheck firstBlockOk 112 9 = true :=
  firstRangeCheck_join firstBlockOk 112 8 1 firstBlockChunk8Prefix8 firstBlockOne120

theorem firstBlockChunk8Prefix10 : firstRangeCheck firstBlockOk 112 10 = true :=
  firstRangeCheck_join firstBlockOk 112 9 1 firstBlockChunk8Prefix9 firstBlockOne121

theorem firstBlockChunk8Prefix11 : firstRangeCheck firstBlockOk 112 11 = true :=
  firstRangeCheck_join firstBlockOk 112 10 1 firstBlockChunk8Prefix10 firstBlockOne122

theorem firstBlockChunk8Prefix12 : firstRangeCheck firstBlockOk 112 12 = true :=
  firstRangeCheck_join firstBlockOk 112 11 1 firstBlockChunk8Prefix11 firstBlockOne123

theorem firstBlockChunk8Prefix13 : firstRangeCheck firstBlockOk 112 13 = true :=
  firstRangeCheck_join firstBlockOk 112 12 1 firstBlockChunk8Prefix12 firstBlockOne124

theorem firstBlockChunk8 : firstRangeCheck firstBlockOk 112 14 = true :=
  firstRangeCheck_join firstBlockOk 112 13 1 firstBlockChunk8Prefix13 firstBlockOne125

#print axioms firstBlockChunk8

end Conjectures.Erdos.P931.FourThree
