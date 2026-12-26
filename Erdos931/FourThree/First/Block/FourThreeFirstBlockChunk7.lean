module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart98
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart103
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart108

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk7Prefix2 : firstRangeCheck firstBlockOk 98 2 = true :=
  firstRangeCheck_join firstBlockOk 98 1 1 firstBlockOne98 firstBlockOne99

theorem firstBlockChunk7Prefix3 : firstRangeCheck firstBlockOk 98 3 = true :=
  firstRangeCheck_join firstBlockOk 98 2 1 firstBlockChunk7Prefix2 firstBlockOne100

theorem firstBlockChunk7Prefix4 : firstRangeCheck firstBlockOk 98 4 = true :=
  firstRangeCheck_join firstBlockOk 98 3 1 firstBlockChunk7Prefix3 firstBlockOne101

theorem firstBlockChunk7Prefix5 : firstRangeCheck firstBlockOk 98 5 = true :=
  firstRangeCheck_join firstBlockOk 98 4 1 firstBlockChunk7Prefix4 firstBlockOne102

theorem firstBlockChunk7Prefix6 : firstRangeCheck firstBlockOk 98 6 = true :=
  firstRangeCheck_join firstBlockOk 98 5 1 firstBlockChunk7Prefix5 firstBlockOne103

theorem firstBlockChunk7Prefix7 : firstRangeCheck firstBlockOk 98 7 = true :=
  firstRangeCheck_join firstBlockOk 98 6 1 firstBlockChunk7Prefix6 firstBlockOne104

theorem firstBlockChunk7Prefix8 : firstRangeCheck firstBlockOk 98 8 = true :=
  firstRangeCheck_join firstBlockOk 98 7 1 firstBlockChunk7Prefix7 firstBlockOne105

theorem firstBlockChunk7Prefix9 : firstRangeCheck firstBlockOk 98 9 = true :=
  firstRangeCheck_join firstBlockOk 98 8 1 firstBlockChunk7Prefix8 firstBlockOne106

theorem firstBlockChunk7Prefix10 : firstRangeCheck firstBlockOk 98 10 = true :=
  firstRangeCheck_join firstBlockOk 98 9 1 firstBlockChunk7Prefix9 firstBlockOne107

theorem firstBlockChunk7Prefix11 : firstRangeCheck firstBlockOk 98 11 = true :=
  firstRangeCheck_join firstBlockOk 98 10 1 firstBlockChunk7Prefix10 firstBlockOne108

theorem firstBlockChunk7Prefix12 : firstRangeCheck firstBlockOk 98 12 = true :=
  firstRangeCheck_join firstBlockOk 98 11 1 firstBlockChunk7Prefix11 firstBlockOne109

theorem firstBlockChunk7Prefix13 : firstRangeCheck firstBlockOk 98 13 = true :=
  firstRangeCheck_join firstBlockOk 98 12 1 firstBlockChunk7Prefix12 firstBlockOne110

theorem firstBlockChunk7 : firstRangeCheck firstBlockOk 98 14 = true :=
  firstRangeCheck_join firstBlockOk 98 13 1 firstBlockChunk7Prefix13 firstBlockOne111

#print axioms firstBlockChunk7

end Conjectures.Erdos.P931.FourThree
