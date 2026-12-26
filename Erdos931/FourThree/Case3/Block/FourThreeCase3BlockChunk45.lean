module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block45Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk45 : case3RangeCheck case3BlockOk 90 2 = true :=
  case3RangeCheck_join case3BlockOk 90 1 1 case3PortBlockOne90 case3PortBlockOne91

#print axioms case3BlockChunk45

end Conjectures.Erdos.P931.FourThree
