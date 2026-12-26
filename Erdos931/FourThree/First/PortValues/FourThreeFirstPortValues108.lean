module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues108 : firstR108.all firstRowOk = true := rfl
#print axioms firstPortValues108

theorem firstPortKeys108 : firstR108.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys108

end Conjectures.Erdos.P931.FourThree
