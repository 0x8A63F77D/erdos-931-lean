module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block2Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block2Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block2Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block2Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block2PortPrefix2 : case2RangeCheck case2BlockOk 28 2 = true :=
  case2RangeCheck_join case2BlockOk 28 1 1 case2PortBlockOne28 case2PortBlockOne29

theorem case2Block2PortPrefix3 : case2RangeCheck case2BlockOk 28 3 = true :=
  case2RangeCheck_join case2BlockOk 28 2 1 case2Block2PortPrefix2 case2PortBlockOne30

theorem case2Block2PortPrefix4 : case2RangeCheck case2BlockOk 28 4 = true :=
  case2RangeCheck_join case2BlockOk 28 3 1 case2Block2PortPrefix3 case2PortBlockOne31

theorem case2Block2PortPrefix5 : case2RangeCheck case2BlockOk 28 5 = true :=
  case2RangeCheck_join case2BlockOk 28 4 1 case2Block2PortPrefix4 case2PortBlockOne32

theorem case2Block2PortPrefix6 : case2RangeCheck case2BlockOk 28 6 = true :=
  case2RangeCheck_join case2BlockOk 28 5 1 case2Block2PortPrefix5 case2PortBlockOne33

theorem case2Block2PortPrefix7 : case2RangeCheck case2BlockOk 28 7 = true :=
  case2RangeCheck_join case2BlockOk 28 6 1 case2Block2PortPrefix6 case2PortBlockOne34

theorem case2Block2PortPrefix8 : case2RangeCheck case2BlockOk 28 8 = true :=
  case2RangeCheck_join case2BlockOk 28 7 1 case2Block2PortPrefix7 case2PortBlockOne35

theorem case2Block2PortPrefix9 : case2RangeCheck case2BlockOk 28 9 = true :=
  case2RangeCheck_join case2BlockOk 28 8 1 case2Block2PortPrefix8 case2PortBlockOne36

theorem case2Block2PortPrefix10 : case2RangeCheck case2BlockOk 28 10 = true :=
  case2RangeCheck_join case2BlockOk 28 9 1 case2Block2PortPrefix9 case2PortBlockOne37

theorem case2Block2PortPrefix11 : case2RangeCheck case2BlockOk 28 11 = true :=
  case2RangeCheck_join case2BlockOk 28 10 1 case2Block2PortPrefix10 case2PortBlockOne38

theorem case2Block2PortPrefix12 : case2RangeCheck case2BlockOk 28 12 = true :=
  case2RangeCheck_join case2BlockOk 28 11 1 case2Block2PortPrefix11 case2PortBlockOne39

theorem case2Block2PortPrefix13 : case2RangeCheck case2BlockOk 28 13 = true :=
  case2RangeCheck_join case2BlockOk 28 12 1 case2Block2PortPrefix12 case2PortBlockOne40

theorem case2BlockChunk2 : case2RangeCheck case2BlockOk 28 14 = true :=
  case2RangeCheck_join case2BlockOk 28 13 1 case2Block2PortPrefix13 case2PortBlockOne41

#print axioms case2BlockChunk2

end Conjectures.Erdos.P931.FourThree
