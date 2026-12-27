module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block4Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block4Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block4Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block4Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block4PortPrefix2 : case2RangeCheck case2BlockOk 56 2 = true :=
  case2RangeCheck_join case2BlockOk 56 1 1 case2PortBlockOne56 case2PortBlockOne57

theorem case2Block4PortPrefix3 : case2RangeCheck case2BlockOk 56 3 = true :=
  case2RangeCheck_join case2BlockOk 56 2 1 case2Block4PortPrefix2 case2PortBlockOne58

theorem case2Block4PortPrefix4 : case2RangeCheck case2BlockOk 56 4 = true :=
  case2RangeCheck_join case2BlockOk 56 3 1 case2Block4PortPrefix3 case2PortBlockOne59

theorem case2Block4PortPrefix5 : case2RangeCheck case2BlockOk 56 5 = true :=
  case2RangeCheck_join case2BlockOk 56 4 1 case2Block4PortPrefix4 case2PortBlockOne60

theorem case2Block4PortPrefix6 : case2RangeCheck case2BlockOk 56 6 = true :=
  case2RangeCheck_join case2BlockOk 56 5 1 case2Block4PortPrefix5 case2PortBlockOne61

theorem case2Block4PortPrefix7 : case2RangeCheck case2BlockOk 56 7 = true :=
  case2RangeCheck_join case2BlockOk 56 6 1 case2Block4PortPrefix6 case2PortBlockOne62

theorem case2Block4PortPrefix8 : case2RangeCheck case2BlockOk 56 8 = true :=
  case2RangeCheck_join case2BlockOk 56 7 1 case2Block4PortPrefix7 case2PortBlockOne63

theorem case2Block4PortPrefix9 : case2RangeCheck case2BlockOk 56 9 = true :=
  case2RangeCheck_join case2BlockOk 56 8 1 case2Block4PortPrefix8 case2PortBlockOne64

theorem case2Block4PortPrefix10 : case2RangeCheck case2BlockOk 56 10 = true :=
  case2RangeCheck_join case2BlockOk 56 9 1 case2Block4PortPrefix9 case2PortBlockOne65

theorem case2Block4PortPrefix11 : case2RangeCheck case2BlockOk 56 11 = true :=
  case2RangeCheck_join case2BlockOk 56 10 1 case2Block4PortPrefix10 case2PortBlockOne66

theorem case2Block4PortPrefix12 : case2RangeCheck case2BlockOk 56 12 = true :=
  case2RangeCheck_join case2BlockOk 56 11 1 case2Block4PortPrefix11 case2PortBlockOne67

theorem case2Block4PortPrefix13 : case2RangeCheck case2BlockOk 56 13 = true :=
  case2RangeCheck_join case2BlockOk 56 12 1 case2Block4PortPrefix12 case2PortBlockOne68

theorem case2BlockChunk4 : case2RangeCheck case2BlockOk 56 14 = true :=
  case2RangeCheck_join case2BlockOk 56 13 1 case2Block4PortPrefix13 case2PortBlockOne69

#print axioms case2BlockChunk4

end Conjectures.Erdos.P931.FourThree
