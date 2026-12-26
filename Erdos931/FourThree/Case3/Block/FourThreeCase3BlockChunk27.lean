module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block27Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk27 : case3RangeCheck case3BlockOk 54 2 = true :=
  case3RangeCheck_join case3BlockOk 54 1 1 case3PortBlockOne54 case3PortBlockOne55

#print axioms case3BlockChunk27

end Conjectures.Erdos.P931.FourThree
