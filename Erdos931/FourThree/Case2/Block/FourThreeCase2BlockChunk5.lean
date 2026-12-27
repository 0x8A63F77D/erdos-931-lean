module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block0Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block5Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block5Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block5Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block5Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block5PortPrefix2 : case2RangeCheck case2BlockOk 70 2 = true :=
  case2RangeCheck_join case2BlockOk 70 1 1 case2PortBlockOne70 case2PortBlockOne71

theorem case2Block5PortPrefix3 : case2RangeCheck case2BlockOk 70 3 = true :=
  case2RangeCheck_join case2BlockOk 70 2 1 case2Block5PortPrefix2 case2PortBlockOne72

theorem case2Block5PortPrefix4 : case2RangeCheck case2BlockOk 70 4 = true :=
  case2RangeCheck_join case2BlockOk 70 3 1 case2Block5PortPrefix3 case2PortBlockOne73

theorem case2Block5PortPrefix5 : case2RangeCheck case2BlockOk 70 5 = true :=
  case2RangeCheck_join case2BlockOk 70 4 1 case2Block5PortPrefix4 case2PortBlockOne74

theorem case2Block5PortPrefix6 : case2RangeCheck case2BlockOk 70 6 = true :=
  case2RangeCheck_join case2BlockOk 70 5 1 case2Block5PortPrefix5 case2PortBlockOne75

theorem case2Block5PortPrefix7 : case2RangeCheck case2BlockOk 70 7 = true :=
  case2RangeCheck_join case2BlockOk 70 6 1 case2Block5PortPrefix6 case2PortBlockOne76

theorem case2Block5PortPrefix8 : case2RangeCheck case2BlockOk 70 8 = true :=
  case2RangeCheck_join case2BlockOk 70 7 1 case2Block5PortPrefix7 case2PortBlockOne77

theorem case2Block5PortPrefix9 : case2RangeCheck case2BlockOk 70 9 = true :=
  case2RangeCheck_join case2BlockOk 70 8 1 case2Block5PortPrefix8 case2PortBlockOne78

theorem case2Block5PortPrefix10 : case2RangeCheck case2BlockOk 70 10 = true :=
  case2RangeCheck_join case2BlockOk 70 9 1 case2Block5PortPrefix9 case2PortBlockOne79

theorem case2Block5PortPrefix11 : case2RangeCheck case2BlockOk 70 11 = true :=
  case2RangeCheck_join case2BlockOk 70 10 1 case2Block5PortPrefix10 case2PortBlockOne80

theorem case2Block5PortPrefix12 : case2RangeCheck case2BlockOk 70 12 = true :=
  case2RangeCheck_join case2BlockOk 70 11 1 case2Block5PortPrefix11 case2PortBlockOne81

theorem case2Block5PortPrefix13 : case2RangeCheck case2BlockOk 70 13 = true :=
  case2RangeCheck_join case2BlockOk 70 12 1 case2Block5PortPrefix12 case2PortBlockOne82

theorem case2BlockChunk5 : case2RangeCheck case2BlockOk 70 14 = true :=
  case2RangeCheck_join case2BlockOk 70 13 1 case2Block5PortPrefix13 case2PortBlockOne83

#print axioms case2BlockChunk5

end Conjectures.Erdos.P931.FourThree
