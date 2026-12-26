module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart70
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart75
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart80

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk5Prefix2 : firstRangeCheck firstBlockOk 70 2 = true :=
  firstRangeCheck_join firstBlockOk 70 1 1 firstBlockOne70 firstBlockOne71

theorem firstBlockChunk5Prefix3 : firstRangeCheck firstBlockOk 70 3 = true :=
  firstRangeCheck_join firstBlockOk 70 2 1 firstBlockChunk5Prefix2 firstBlockOne72

theorem firstBlockChunk5Prefix4 : firstRangeCheck firstBlockOk 70 4 = true :=
  firstRangeCheck_join firstBlockOk 70 3 1 firstBlockChunk5Prefix3 firstBlockOne73

theorem firstBlockChunk5Prefix5 : firstRangeCheck firstBlockOk 70 5 = true :=
  firstRangeCheck_join firstBlockOk 70 4 1 firstBlockChunk5Prefix4 firstBlockOne74

theorem firstBlockChunk5Prefix6 : firstRangeCheck firstBlockOk 70 6 = true :=
  firstRangeCheck_join firstBlockOk 70 5 1 firstBlockChunk5Prefix5 firstBlockOne75

theorem firstBlockChunk5Prefix7 : firstRangeCheck firstBlockOk 70 7 = true :=
  firstRangeCheck_join firstBlockOk 70 6 1 firstBlockChunk5Prefix6 firstBlockOne76

theorem firstBlockChunk5Prefix8 : firstRangeCheck firstBlockOk 70 8 = true :=
  firstRangeCheck_join firstBlockOk 70 7 1 firstBlockChunk5Prefix7 firstBlockOne77

theorem firstBlockChunk5Prefix9 : firstRangeCheck firstBlockOk 70 9 = true :=
  firstRangeCheck_join firstBlockOk 70 8 1 firstBlockChunk5Prefix8 firstBlockOne78

theorem firstBlockChunk5Prefix10 : firstRangeCheck firstBlockOk 70 10 = true :=
  firstRangeCheck_join firstBlockOk 70 9 1 firstBlockChunk5Prefix9 firstBlockOne79

theorem firstBlockChunk5Prefix11 : firstRangeCheck firstBlockOk 70 11 = true :=
  firstRangeCheck_join firstBlockOk 70 10 1 firstBlockChunk5Prefix10 firstBlockOne80

theorem firstBlockChunk5Prefix12 : firstRangeCheck firstBlockOk 70 12 = true :=
  firstRangeCheck_join firstBlockOk 70 11 1 firstBlockChunk5Prefix11 firstBlockOne81

theorem firstBlockChunk5Prefix13 : firstRangeCheck firstBlockOk 70 13 = true :=
  firstRangeCheck_join firstBlockOk 70 12 1 firstBlockChunk5Prefix12 firstBlockOne82

theorem firstBlockChunk5 : firstRangeCheck firstBlockOk 70 14 = true :=
  firstRangeCheck_join firstBlockOk 70 13 1 firstBlockChunk5Prefix13 firstBlockOne83

#print axioms firstBlockChunk5

end Conjectures.Erdos.P931.FourThree
