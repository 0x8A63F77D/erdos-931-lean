module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues58 : firstR58.all firstRowOk = true := rfl
#print axioms firstPortValues58

theorem firstPortKeys58 : firstR58.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys58

end Conjectures.Erdos.P931.FourThree
