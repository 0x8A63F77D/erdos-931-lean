module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block44Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk44 : case3RangeCheck case3BlockOk 88 2 = true :=
  case3RangeCheck_join case3BlockOk 88 1 1 case3PortBlockOne88 case3PortBlockOne89

#print axioms case3BlockChunk44

end Conjectures.Erdos.P931.FourThree
