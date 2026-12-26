module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block15Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk15 : case3RangeCheck case3BlockOk 30 2 = true :=
  case3RangeCheck_join case3BlockOk 30 1 1 case3PortBlockOne30 case3PortBlockOne31

#print axioms case3BlockChunk15

end Conjectures.Erdos.P931.FourThree
