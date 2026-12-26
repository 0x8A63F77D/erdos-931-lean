module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block8Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk8 : case3RangeCheck case3BlockOk 16 2 = true :=
  case3RangeCheck_join case3BlockOk 16 1 1 case3PortBlockOne16 case3PortBlockOne17

#print axioms case3BlockChunk8

end Conjectures.Erdos.P931.FourThree
