module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block8Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block8Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block8Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block8Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block8Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block8PortPrefix2 : case2RangeCheck case2BlockOk 112 2 = true :=
  case2RangeCheck_join case2BlockOk 112 1 1 case2PortBlockOne112 case2PortBlockOne113

theorem case2Block8PortPrefix3 : case2RangeCheck case2BlockOk 112 3 = true :=
  case2RangeCheck_join case2BlockOk 112 2 1 case2Block8PortPrefix2 case2PortBlockOne114

theorem case2Block8PortPrefix4 : case2RangeCheck case2BlockOk 112 4 = true :=
  case2RangeCheck_join case2BlockOk 112 3 1 case2Block8PortPrefix3 case2PortBlockOne115

theorem case2Block8PortPrefix5 : case2RangeCheck case2BlockOk 112 5 = true :=
  case2RangeCheck_join case2BlockOk 112 4 1 case2Block8PortPrefix4 case2PortBlockOne116

theorem case2Block8PortPrefix6 : case2RangeCheck case2BlockOk 112 6 = true :=
  case2RangeCheck_join case2BlockOk 112 5 1 case2Block8PortPrefix5 case2PortBlockOne117

theorem case2Block8PortPrefix7 : case2RangeCheck case2BlockOk 112 7 = true :=
  case2RangeCheck_join case2BlockOk 112 6 1 case2Block8PortPrefix6 case2PortBlockOne118

theorem case2Block8PortPrefix8 : case2RangeCheck case2BlockOk 112 8 = true :=
  case2RangeCheck_join case2BlockOk 112 7 1 case2Block8PortPrefix7 case2PortBlockOne119

theorem case2Block8PortPrefix9 : case2RangeCheck case2BlockOk 112 9 = true :=
  case2RangeCheck_join case2BlockOk 112 8 1 case2Block8PortPrefix8 case2PortBlockOne120

theorem case2Block8PortPrefix10 : case2RangeCheck case2BlockOk 112 10 = true :=
  case2RangeCheck_join case2BlockOk 112 9 1 case2Block8PortPrefix9 case2PortBlockOne121

theorem case2Block8PortPrefix11 : case2RangeCheck case2BlockOk 112 11 = true :=
  case2RangeCheck_join case2BlockOk 112 10 1 case2Block8PortPrefix10 case2PortBlockOne122

theorem case2Block8PortPrefix12 : case2RangeCheck case2BlockOk 112 12 = true :=
  case2RangeCheck_join case2BlockOk 112 11 1 case2Block8PortPrefix11 case2PortBlockOne123

theorem case2Block8PortPrefix13 : case2RangeCheck case2BlockOk 112 13 = true :=
  case2RangeCheck_join case2BlockOk 112 12 1 case2Block8PortPrefix12 case2PortBlockOne124

theorem case2BlockChunk8 : case2RangeCheck case2BlockOk 112 14 = true :=
  case2RangeCheck_join case2BlockOk 112 13 1 case2Block8PortPrefix13 case2PortBlockOne125

#print axioms case2BlockChunk8

end Conjectures.Erdos.P931.FourThree
