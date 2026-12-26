module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block46Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk46 : case3RangeCheck case3BlockOk 92 2 = true :=
  case3RangeCheck_join case3BlockOk 92 1 1 case3PortBlockOne92 case3PortBlockOne93

#print axioms case3BlockChunk46

end Conjectures.Erdos.P931.FourThree
