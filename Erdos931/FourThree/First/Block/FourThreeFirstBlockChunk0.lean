module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockOne0
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart1
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart5
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockPart9

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockPrefix2 : firstRangeCheck firstBlockOk 0 2 = true :=
  firstRangeCheck_join firstBlockOk 0 1 1 firstBlockOne0 firstBlockOne1

theorem firstBlockPrefix3 : firstRangeCheck firstBlockOk 0 3 = true :=
  firstRangeCheck_join firstBlockOk 0 2 1 firstBlockPrefix2 firstBlockOne2

theorem firstBlockPrefix4 : firstRangeCheck firstBlockOk 0 4 = true :=
  firstRangeCheck_join firstBlockOk 0 3 1 firstBlockPrefix3 firstBlockOne3

theorem firstBlockPrefix5 : firstRangeCheck firstBlockOk 0 5 = true :=
  firstRangeCheck_join firstBlockOk 0 4 1 firstBlockPrefix4 firstBlockOne4

theorem firstBlockPrefix6 : firstRangeCheck firstBlockOk 0 6 = true :=
  firstRangeCheck_join firstBlockOk 0 5 1 firstBlockPrefix5 firstBlockOne5

theorem firstBlockPrefix7 : firstRangeCheck firstBlockOk 0 7 = true :=
  firstRangeCheck_join firstBlockOk 0 6 1 firstBlockPrefix6 firstBlockOne6

theorem firstBlockPrefix8 : firstRangeCheck firstBlockOk 0 8 = true :=
  firstRangeCheck_join firstBlockOk 0 7 1 firstBlockPrefix7 firstBlockOne7

theorem firstBlockPrefix9 : firstRangeCheck firstBlockOk 0 9 = true :=
  firstRangeCheck_join firstBlockOk 0 8 1 firstBlockPrefix8 firstBlockOne8

theorem firstBlockPrefix10 : firstRangeCheck firstBlockOk 0 10 = true :=
  firstRangeCheck_join firstBlockOk 0 9 1 firstBlockPrefix9 firstBlockOne9

theorem firstBlockPrefix11 : firstRangeCheck firstBlockOk 0 11 = true :=
  firstRangeCheck_join firstBlockOk 0 10 1 firstBlockPrefix10 firstBlockOne10

theorem firstBlockPrefix12 : firstRangeCheck firstBlockOk 0 12 = true :=
  firstRangeCheck_join firstBlockOk 0 11 1 firstBlockPrefix11 firstBlockOne11

theorem firstBlockPrefix13 : firstRangeCheck firstBlockOk 0 13 = true :=
  firstRangeCheck_join firstBlockOk 0 12 1 firstBlockPrefix12 firstBlockOne12

theorem firstBlockChunk0 : firstRangeCheck firstBlockOk 0 14 = true :=
  firstRangeCheck_join firstBlockOk 0 13 1 firstBlockPrefix13 firstBlockOne13

#print axioms firstBlockChunk0

end Conjectures.Erdos.P931.FourThree
