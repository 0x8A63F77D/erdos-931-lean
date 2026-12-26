module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block6Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block6Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block6Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block6Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block6Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block6PortPrefix2 : case2RangeCheck case2BlockOk 84 2 = true :=
  case2RangeCheck_join case2BlockOk 84 1 1 case2PortBlockOne84 case2PortBlockOne85

theorem case2Block6PortPrefix3 : case2RangeCheck case2BlockOk 84 3 = true :=
  case2RangeCheck_join case2BlockOk 84 2 1 case2Block6PortPrefix2 case2PortBlockOne86

theorem case2Block6PortPrefix4 : case2RangeCheck case2BlockOk 84 4 = true :=
  case2RangeCheck_join case2BlockOk 84 3 1 case2Block6PortPrefix3 case2PortBlockOne87

theorem case2Block6PortPrefix5 : case2RangeCheck case2BlockOk 84 5 = true :=
  case2RangeCheck_join case2BlockOk 84 4 1 case2Block6PortPrefix4 case2PortBlockOne88

theorem case2Block6PortPrefix6 : case2RangeCheck case2BlockOk 84 6 = true :=
  case2RangeCheck_join case2BlockOk 84 5 1 case2Block6PortPrefix5 case2PortBlockOne89

theorem case2Block6PortPrefix7 : case2RangeCheck case2BlockOk 84 7 = true :=
  case2RangeCheck_join case2BlockOk 84 6 1 case2Block6PortPrefix6 case2PortBlockOne90

theorem case2Block6PortPrefix8 : case2RangeCheck case2BlockOk 84 8 = true :=
  case2RangeCheck_join case2BlockOk 84 7 1 case2Block6PortPrefix7 case2PortBlockOne91

theorem case2Block6PortPrefix9 : case2RangeCheck case2BlockOk 84 9 = true :=
  case2RangeCheck_join case2BlockOk 84 8 1 case2Block6PortPrefix8 case2PortBlockOne92

theorem case2Block6PortPrefix10 : case2RangeCheck case2BlockOk 84 10 = true :=
  case2RangeCheck_join case2BlockOk 84 9 1 case2Block6PortPrefix9 case2PortBlockOne93

theorem case2Block6PortPrefix11 : case2RangeCheck case2BlockOk 84 11 = true :=
  case2RangeCheck_join case2BlockOk 84 10 1 case2Block6PortPrefix10 case2PortBlockOne94

theorem case2Block6PortPrefix12 : case2RangeCheck case2BlockOk 84 12 = true :=
  case2RangeCheck_join case2BlockOk 84 11 1 case2Block6PortPrefix11 case2PortBlockOne95

theorem case2Block6PortPrefix13 : case2RangeCheck case2BlockOk 84 13 = true :=
  case2RangeCheck_join case2BlockOk 84 12 1 case2Block6PortPrefix12 case2PortBlockOne96

theorem case2BlockChunk6 : case2RangeCheck case2BlockOk 84 14 = true :=
  case2RangeCheck_join case2BlockOk 84 13 1 case2Block6PortPrefix13 case2PortBlockOne97

#print axioms case2BlockChunk6

end Conjectures.Erdos.P931.FourThree
