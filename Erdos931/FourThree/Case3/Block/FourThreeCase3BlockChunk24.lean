module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block24Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk24 : case3RangeCheck case3BlockOk 48 2 = true :=
  case3RangeCheck_join case3BlockOk 48 1 1 case3PortBlockOne48 case3PortBlockOne49

#print axioms case3BlockChunk24

end Conjectures.Erdos.P931.FourThree
