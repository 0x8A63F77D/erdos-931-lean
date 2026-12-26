module
public import Conjectures.Erdos.P931.FourThreeCase3Block28Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk28 : case3RangeCheck case3BlockOk 56 2 = true :=
  case3RangeCheck_join case3BlockOk 56 1 1 case3PortBlockOne56 case3PortBlockOne57

#print axioms case3BlockChunk28

end Conjectures.Erdos.P931.FourThree
