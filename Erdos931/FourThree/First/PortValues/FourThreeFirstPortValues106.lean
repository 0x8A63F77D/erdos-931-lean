module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues106 : firstR106.all firstRowOk = true := rfl
#print axioms firstPortValues106

theorem firstPortKeys106 : firstR106.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys106

end Conjectures.Erdos.P931.FourThree
