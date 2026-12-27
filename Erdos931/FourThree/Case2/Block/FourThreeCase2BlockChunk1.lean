module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block1Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block1Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block1Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block1Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block1PortPrefix2 : case2RangeCheck case2BlockOk 14 2 = true :=
  case2RangeCheck_join case2BlockOk 14 1 1 case2PortBlockOne14 case2PortBlockOne15

theorem case2Block1PortPrefix3 : case2RangeCheck case2BlockOk 14 3 = true :=
  case2RangeCheck_join case2BlockOk 14 2 1 case2Block1PortPrefix2 case2PortBlockOne16

theorem case2Block1PortPrefix4 : case2RangeCheck case2BlockOk 14 4 = true :=
  case2RangeCheck_join case2BlockOk 14 3 1 case2Block1PortPrefix3 case2PortBlockOne17

theorem case2Block1PortPrefix5 : case2RangeCheck case2BlockOk 14 5 = true :=
  case2RangeCheck_join case2BlockOk 14 4 1 case2Block1PortPrefix4 case2PortBlockOne18

theorem case2Block1PortPrefix6 : case2RangeCheck case2BlockOk 14 6 = true :=
  case2RangeCheck_join case2BlockOk 14 5 1 case2Block1PortPrefix5 case2PortBlockOne19

theorem case2Block1PortPrefix7 : case2RangeCheck case2BlockOk 14 7 = true :=
  case2RangeCheck_join case2BlockOk 14 6 1 case2Block1PortPrefix6 case2PortBlockOne20

theorem case2Block1PortPrefix8 : case2RangeCheck case2BlockOk 14 8 = true :=
  case2RangeCheck_join case2BlockOk 14 7 1 case2Block1PortPrefix7 case2PortBlockOne21

theorem case2Block1PortPrefix9 : case2RangeCheck case2BlockOk 14 9 = true :=
  case2RangeCheck_join case2BlockOk 14 8 1 case2Block1PortPrefix8 case2PortBlockOne22

theorem case2Block1PortPrefix10 : case2RangeCheck case2BlockOk 14 10 = true :=
  case2RangeCheck_join case2BlockOk 14 9 1 case2Block1PortPrefix9 case2PortBlockOne23

theorem case2Block1PortPrefix11 : case2RangeCheck case2BlockOk 14 11 = true :=
  case2RangeCheck_join case2BlockOk 14 10 1 case2Block1PortPrefix10 case2PortBlockOne24

theorem case2Block1PortPrefix12 : case2RangeCheck case2BlockOk 14 12 = true :=
  case2RangeCheck_join case2BlockOk 14 11 1 case2Block1PortPrefix11 case2PortBlockOne25

theorem case2Block1PortPrefix13 : case2RangeCheck case2BlockOk 14 13 = true :=
  case2RangeCheck_join case2BlockOk 14 12 1 case2Block1PortPrefix12 case2PortBlockOne26

theorem case2BlockChunk1 : case2RangeCheck case2BlockOk 14 14 = true :=
  case2RangeCheck_join case2BlockOk 14 13 1 case2Block1PortPrefix13 case2PortBlockOne27

#print axioms case2BlockChunk1

end Conjectures.Erdos.P931.FourThree
