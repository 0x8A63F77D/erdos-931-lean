module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block23Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk23 : case3RangeCheck case3BlockOk 46 2 = true :=
  case3RangeCheck_join case3BlockOk 46 1 1 case3PortBlockOne46 case3PortBlockOne47

#print axioms case3BlockChunk23

end Conjectures.Erdos.P931.FourThree
