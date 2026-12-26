module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block7Port0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block7Port3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block7Port6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block7Port9
public import Erdos931.FourThree.Case2.Block.FourThreeCase2Block7Port12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Block7PortPrefix2 : case2RangeCheck case2BlockOk 98 2 = true :=
  case2RangeCheck_join case2BlockOk 98 1 1 case2PortBlockOne98 case2PortBlockOne99

theorem case2Block7PortPrefix3 : case2RangeCheck case2BlockOk 98 3 = true :=
  case2RangeCheck_join case2BlockOk 98 2 1 case2Block7PortPrefix2 case2PortBlockOne100

theorem case2Block7PortPrefix4 : case2RangeCheck case2BlockOk 98 4 = true :=
  case2RangeCheck_join case2BlockOk 98 3 1 case2Block7PortPrefix3 case2PortBlockOne101

theorem case2Block7PortPrefix5 : case2RangeCheck case2BlockOk 98 5 = true :=
  case2RangeCheck_join case2BlockOk 98 4 1 case2Block7PortPrefix4 case2PortBlockOne102

theorem case2Block7PortPrefix6 : case2RangeCheck case2BlockOk 98 6 = true :=
  case2RangeCheck_join case2BlockOk 98 5 1 case2Block7PortPrefix5 case2PortBlockOne103

theorem case2Block7PortPrefix7 : case2RangeCheck case2BlockOk 98 7 = true :=
  case2RangeCheck_join case2BlockOk 98 6 1 case2Block7PortPrefix6 case2PortBlockOne104

theorem case2Block7PortPrefix8 : case2RangeCheck case2BlockOk 98 8 = true :=
  case2RangeCheck_join case2BlockOk 98 7 1 case2Block7PortPrefix7 case2PortBlockOne105

theorem case2Block7PortPrefix9 : case2RangeCheck case2BlockOk 98 9 = true :=
  case2RangeCheck_join case2BlockOk 98 8 1 case2Block7PortPrefix8 case2PortBlockOne106

theorem case2Block7PortPrefix10 : case2RangeCheck case2BlockOk 98 10 = true :=
  case2RangeCheck_join case2BlockOk 98 9 1 case2Block7PortPrefix9 case2PortBlockOne107

theorem case2Block7PortPrefix11 : case2RangeCheck case2BlockOk 98 11 = true :=
  case2RangeCheck_join case2BlockOk 98 10 1 case2Block7PortPrefix10 case2PortBlockOne108

theorem case2Block7PortPrefix12 : case2RangeCheck case2BlockOk 98 12 = true :=
  case2RangeCheck_join case2BlockOk 98 11 1 case2Block7PortPrefix11 case2PortBlockOne109

theorem case2Block7PortPrefix13 : case2RangeCheck case2BlockOk 98 13 = true :=
  case2RangeCheck_join case2BlockOk 98 12 1 case2Block7PortPrefix12 case2PortBlockOne110

theorem case2BlockChunk7 : case2RangeCheck case2BlockOk 98 14 = true :=
  case2RangeCheck_join case2BlockOk 98 13 1 case2Block7PortPrefix13 case2PortBlockOne111

#print axioms case2BlockChunk7

end Conjectures.Erdos.P931.FourThree
