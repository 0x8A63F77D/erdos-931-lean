module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block3Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block3Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block3Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block3Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block3PortPrefix2 : case2RangeCheck case2BlockOk 42 2 = true :=
  case2RangeCheck_join case2BlockOk 42 1 1 case2PortBlockOne42 case2PortBlockOne43

theorem case2Block3PortPrefix3 : case2RangeCheck case2BlockOk 42 3 = true :=
  case2RangeCheck_join case2BlockOk 42 2 1 case2Block3PortPrefix2 case2PortBlockOne44

theorem case2Block3PortPrefix4 : case2RangeCheck case2BlockOk 42 4 = true :=
  case2RangeCheck_join case2BlockOk 42 3 1 case2Block3PortPrefix3 case2PortBlockOne45

theorem case2Block3PortPrefix5 : case2RangeCheck case2BlockOk 42 5 = true :=
  case2RangeCheck_join case2BlockOk 42 4 1 case2Block3PortPrefix4 case2PortBlockOne46

theorem case2Block3PortPrefix6 : case2RangeCheck case2BlockOk 42 6 = true :=
  case2RangeCheck_join case2BlockOk 42 5 1 case2Block3PortPrefix5 case2PortBlockOne47

theorem case2Block3PortPrefix7 : case2RangeCheck case2BlockOk 42 7 = true :=
  case2RangeCheck_join case2BlockOk 42 6 1 case2Block3PortPrefix6 case2PortBlockOne48

theorem case2Block3PortPrefix8 : case2RangeCheck case2BlockOk 42 8 = true :=
  case2RangeCheck_join case2BlockOk 42 7 1 case2Block3PortPrefix7 case2PortBlockOne49

theorem case2Block3PortPrefix9 : case2RangeCheck case2BlockOk 42 9 = true :=
  case2RangeCheck_join case2BlockOk 42 8 1 case2Block3PortPrefix8 case2PortBlockOne50

theorem case2Block3PortPrefix10 : case2RangeCheck case2BlockOk 42 10 = true :=
  case2RangeCheck_join case2BlockOk 42 9 1 case2Block3PortPrefix9 case2PortBlockOne51

theorem case2Block3PortPrefix11 : case2RangeCheck case2BlockOk 42 11 = true :=
  case2RangeCheck_join case2BlockOk 42 10 1 case2Block3PortPrefix10 case2PortBlockOne52

theorem case2Block3PortPrefix12 : case2RangeCheck case2BlockOk 42 12 = true :=
  case2RangeCheck_join case2BlockOk 42 11 1 case2Block3PortPrefix11 case2PortBlockOne53

theorem case2Block3PortPrefix13 : case2RangeCheck case2BlockOk 42 13 = true :=
  case2RangeCheck_join case2BlockOk 42 12 1 case2Block3PortPrefix12 case2PortBlockOne54

theorem case2BlockChunk3 : case2RangeCheck case2BlockOk 42 14 = true :=
  case2RangeCheck_join case2BlockOk 42 13 1 case2Block3PortPrefix13 case2PortBlockOne55

#print axioms case2BlockChunk3

end Conjectures.Erdos.P931.FourThree
