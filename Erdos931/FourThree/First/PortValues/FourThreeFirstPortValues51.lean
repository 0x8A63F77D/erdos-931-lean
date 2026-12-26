module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues51 : firstR51.all firstRowOk = true := rfl
#print axioms firstPortValues51

theorem firstPortKeys51 : firstR51.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys51

end Conjectures.Erdos.P931.FourThree
