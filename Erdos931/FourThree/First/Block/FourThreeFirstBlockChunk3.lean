module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart42
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart47
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart52

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockChunk3Prefix2 : firstRangeCheck firstBlockOk 42 2 = true :=
  firstRangeCheck_join firstBlockOk 42 1 1 firstBlockOne42 firstBlockOne43

theorem firstBlockChunk3Prefix3 : firstRangeCheck firstBlockOk 42 3 = true :=
  firstRangeCheck_join firstBlockOk 42 2 1 firstBlockChunk3Prefix2 firstBlockOne44

theorem firstBlockChunk3Prefix4 : firstRangeCheck firstBlockOk 42 4 = true :=
  firstRangeCheck_join firstBlockOk 42 3 1 firstBlockChunk3Prefix3 firstBlockOne45

theorem firstBlockChunk3Prefix5 : firstRangeCheck firstBlockOk 42 5 = true :=
  firstRangeCheck_join firstBlockOk 42 4 1 firstBlockChunk3Prefix4 firstBlockOne46

theorem firstBlockChunk3Prefix6 : firstRangeCheck firstBlockOk 42 6 = true :=
  firstRangeCheck_join firstBlockOk 42 5 1 firstBlockChunk3Prefix5 firstBlockOne47

theorem firstBlockChunk3Prefix7 : firstRangeCheck firstBlockOk 42 7 = true :=
  firstRangeCheck_join firstBlockOk 42 6 1 firstBlockChunk3Prefix6 firstBlockOne48

theorem firstBlockChunk3Prefix8 : firstRangeCheck firstBlockOk 42 8 = true :=
  firstRangeCheck_join firstBlockOk 42 7 1 firstBlockChunk3Prefix7 firstBlockOne49

theorem firstBlockChunk3Prefix9 : firstRangeCheck firstBlockOk 42 9 = true :=
  firstRangeCheck_join firstBlockOk 42 8 1 firstBlockChunk3Prefix8 firstBlockOne50

theorem firstBlockChunk3Prefix10 : firstRangeCheck firstBlockOk 42 10 = true :=
  firstRangeCheck_join firstBlockOk 42 9 1 firstBlockChunk3Prefix9 firstBlockOne51

theorem firstBlockChunk3Prefix11 : firstRangeCheck firstBlockOk 42 11 = true :=
  firstRangeCheck_join firstBlockOk 42 10 1 firstBlockChunk3Prefix10 firstBlockOne52

theorem firstBlockChunk3Prefix12 : firstRangeCheck firstBlockOk 42 12 = true :=
  firstRangeCheck_join firstBlockOk 42 11 1 firstBlockChunk3Prefix11 firstBlockOne53

theorem firstBlockChunk3Prefix13 : firstRangeCheck firstBlockOk 42 13 = true :=
  firstRangeCheck_join firstBlockOk 42 12 1 firstBlockChunk3Prefix12 firstBlockOne54

theorem firstBlockChunk3 : firstRangeCheck firstBlockOk 42 14 = true :=
  firstRangeCheck_join firstBlockOk 42 13 1 firstBlockChunk3Prefix13 firstBlockOne55

#print axioms firstBlockChunk3

end Conjectures.Erdos.P931.FourThree
