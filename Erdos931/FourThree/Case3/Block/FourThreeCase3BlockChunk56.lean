module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block56Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk56 : case3RangeCheck case3BlockOk 112 2 = true :=
  case3RangeCheck_join case3BlockOk 112 1 1 case3PortBlockOne112 case3PortBlockOne113

#print axioms case3BlockChunk56

end Conjectures.Erdos.P931.FourThree
