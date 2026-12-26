module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart84
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart89
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart94

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk6Prefix2 : firstRangeCheck firstBlockOk 84 2 = true :=
  firstRangeCheck_join firstBlockOk 84 1 1 firstBlockOne84 firstBlockOne85

theorem firstBlockChunk6Prefix3 : firstRangeCheck firstBlockOk 84 3 = true :=
  firstRangeCheck_join firstBlockOk 84 2 1 firstBlockChunk6Prefix2 firstBlockOne86

theorem firstBlockChunk6Prefix4 : firstRangeCheck firstBlockOk 84 4 = true :=
  firstRangeCheck_join firstBlockOk 84 3 1 firstBlockChunk6Prefix3 firstBlockOne87

theorem firstBlockChunk6Prefix5 : firstRangeCheck firstBlockOk 84 5 = true :=
  firstRangeCheck_join firstBlockOk 84 4 1 firstBlockChunk6Prefix4 firstBlockOne88

theorem firstBlockChunk6Prefix6 : firstRangeCheck firstBlockOk 84 6 = true :=
  firstRangeCheck_join firstBlockOk 84 5 1 firstBlockChunk6Prefix5 firstBlockOne89

theorem firstBlockChunk6Prefix7 : firstRangeCheck firstBlockOk 84 7 = true :=
  firstRangeCheck_join firstBlockOk 84 6 1 firstBlockChunk6Prefix6 firstBlockOne90

theorem firstBlockChunk6Prefix8 : firstRangeCheck firstBlockOk 84 8 = true :=
  firstRangeCheck_join firstBlockOk 84 7 1 firstBlockChunk6Prefix7 firstBlockOne91

theorem firstBlockChunk6Prefix9 : firstRangeCheck firstBlockOk 84 9 = true :=
  firstRangeCheck_join firstBlockOk 84 8 1 firstBlockChunk6Prefix8 firstBlockOne92

theorem firstBlockChunk6Prefix10 : firstRangeCheck firstBlockOk 84 10 = true :=
  firstRangeCheck_join firstBlockOk 84 9 1 firstBlockChunk6Prefix9 firstBlockOne93

theorem firstBlockChunk6Prefix11 : firstRangeCheck firstBlockOk 84 11 = true :=
  firstRangeCheck_join firstBlockOk 84 10 1 firstBlockChunk6Prefix10 firstBlockOne94

theorem firstBlockChunk6Prefix12 : firstRangeCheck firstBlockOk 84 12 = true :=
  firstRangeCheck_join firstBlockOk 84 11 1 firstBlockChunk6Prefix11 firstBlockOne95

theorem firstBlockChunk6Prefix13 : firstRangeCheck firstBlockOk 84 13 = true :=
  firstRangeCheck_join firstBlockOk 84 12 1 firstBlockChunk6Prefix12 firstBlockOne96

theorem firstBlockChunk6 : firstRangeCheck firstBlockOk 84 14 = true :=
  firstRangeCheck_join firstBlockOk 84 13 1 firstBlockChunk6Prefix13 firstBlockOne97

#print axioms firstBlockChunk6

end Conjectures.Erdos.P931.FourThree
