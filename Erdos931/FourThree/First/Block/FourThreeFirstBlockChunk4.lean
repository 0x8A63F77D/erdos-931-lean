module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart56
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart61
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart66

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk4Prefix2 : firstRangeCheck firstBlockOk 56 2 = true :=
  firstRangeCheck_join firstBlockOk 56 1 1 firstBlockOne56 firstBlockOne57

theorem firstBlockChunk4Prefix3 : firstRangeCheck firstBlockOk 56 3 = true :=
  firstRangeCheck_join firstBlockOk 56 2 1 firstBlockChunk4Prefix2 firstBlockOne58

theorem firstBlockChunk4Prefix4 : firstRangeCheck firstBlockOk 56 4 = true :=
  firstRangeCheck_join firstBlockOk 56 3 1 firstBlockChunk4Prefix3 firstBlockOne59

theorem firstBlockChunk4Prefix5 : firstRangeCheck firstBlockOk 56 5 = true :=
  firstRangeCheck_join firstBlockOk 56 4 1 firstBlockChunk4Prefix4 firstBlockOne60

theorem firstBlockChunk4Prefix6 : firstRangeCheck firstBlockOk 56 6 = true :=
  firstRangeCheck_join firstBlockOk 56 5 1 firstBlockChunk4Prefix5 firstBlockOne61

theorem firstBlockChunk4Prefix7 : firstRangeCheck firstBlockOk 56 7 = true :=
  firstRangeCheck_join firstBlockOk 56 6 1 firstBlockChunk4Prefix6 firstBlockOne62

theorem firstBlockChunk4Prefix8 : firstRangeCheck firstBlockOk 56 8 = true :=
  firstRangeCheck_join firstBlockOk 56 7 1 firstBlockChunk4Prefix7 firstBlockOne63

theorem firstBlockChunk4Prefix9 : firstRangeCheck firstBlockOk 56 9 = true :=
  firstRangeCheck_join firstBlockOk 56 8 1 firstBlockChunk4Prefix8 firstBlockOne64

theorem firstBlockChunk4Prefix10 : firstRangeCheck firstBlockOk 56 10 = true :=
  firstRangeCheck_join firstBlockOk 56 9 1 firstBlockChunk4Prefix9 firstBlockOne65

theorem firstBlockChunk4Prefix11 : firstRangeCheck firstBlockOk 56 11 = true :=
  firstRangeCheck_join firstBlockOk 56 10 1 firstBlockChunk4Prefix10 firstBlockOne66

theorem firstBlockChunk4Prefix12 : firstRangeCheck firstBlockOk 56 12 = true :=
  firstRangeCheck_join firstBlockOk 56 11 1 firstBlockChunk4Prefix11 firstBlockOne67

theorem firstBlockChunk4Prefix13 : firstRangeCheck firstBlockOk 56 13 = true :=
  firstRangeCheck_join firstBlockOk 56 12 1 firstBlockChunk4Prefix12 firstBlockOne68

theorem firstBlockChunk4 : firstRangeCheck firstBlockOk 56 14 = true :=
  firstRangeCheck_join firstBlockOk 56 13 1 firstBlockChunk4Prefix13 firstBlockOne69

#print axioms firstBlockChunk4

end Conjectures.Erdos.P931.FourThree
