module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block0PortPrefix2 : case2RangeCheck case2BlockOk 0 2 = true :=
  case2RangeCheck_join case2BlockOk 0 1 1 case2PortBlockOne0 case2PortBlockOne1

theorem case2Block0PortPrefix3 : case2RangeCheck case2BlockOk 0 3 = true :=
  case2RangeCheck_join case2BlockOk 0 2 1 case2Block0PortPrefix2 case2PortBlockOne2

theorem case2Block0PortPrefix4 : case2RangeCheck case2BlockOk 0 4 = true :=
  case2RangeCheck_join case2BlockOk 0 3 1 case2Block0PortPrefix3 case2PortBlockOne3

theorem case2Block0PortPrefix5 : case2RangeCheck case2BlockOk 0 5 = true :=
  case2RangeCheck_join case2BlockOk 0 4 1 case2Block0PortPrefix4 case2PortBlockOne4

theorem case2Block0PortPrefix6 : case2RangeCheck case2BlockOk 0 6 = true :=
  case2RangeCheck_join case2BlockOk 0 5 1 case2Block0PortPrefix5 case2PortBlockOne5

theorem case2Block0PortPrefix7 : case2RangeCheck case2BlockOk 0 7 = true :=
  case2RangeCheck_join case2BlockOk 0 6 1 case2Block0PortPrefix6 case2PortBlockOne6

theorem case2Block0PortPrefix8 : case2RangeCheck case2BlockOk 0 8 = true :=
  case2RangeCheck_join case2BlockOk 0 7 1 case2Block0PortPrefix7 case2PortBlockOne7

theorem case2Block0PortPrefix9 : case2RangeCheck case2BlockOk 0 9 = true :=
  case2RangeCheck_join case2BlockOk 0 8 1 case2Block0PortPrefix8 case2PortBlockOne8

theorem case2Block0PortPrefix10 : case2RangeCheck case2BlockOk 0 10 = true :=
  case2RangeCheck_join case2BlockOk 0 9 1 case2Block0PortPrefix9 case2PortBlockOne9

theorem case2Block0PortPrefix11 : case2RangeCheck case2BlockOk 0 11 = true :=
  case2RangeCheck_join case2BlockOk 0 10 1 case2Block0PortPrefix10 case2PortBlockOne10

theorem case2Block0PortPrefix12 : case2RangeCheck case2BlockOk 0 12 = true :=
  case2RangeCheck_join case2BlockOk 0 11 1 case2Block0PortPrefix11 case2PortBlockOne11

theorem case2Block0PortPrefix13 : case2RangeCheck case2BlockOk 0 13 = true :=
  case2RangeCheck_join case2BlockOk 0 12 1 case2Block0PortPrefix12 case2PortBlockOne12

theorem case2BlockChunk0 : case2RangeCheck case2BlockOk 0 14 = true :=
  case2RangeCheck_join case2BlockOk 0 13 1 case2Block0PortPrefix13 case2PortBlockOne13

#print axioms case2BlockChunk0

end Conjectures.Erdos.P931.FourThree
