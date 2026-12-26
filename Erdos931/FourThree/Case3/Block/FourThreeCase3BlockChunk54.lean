module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block54Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk54 : case3RangeCheck case3BlockOk 108 2 = true :=
  case3RangeCheck_join case3BlockOk 108 1 1 case3PortBlockOne108 case3PortBlockOne109

#print axioms case3BlockChunk54

end Conjectures.Erdos.P931.FourThree
