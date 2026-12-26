module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues124 : firstR124.all firstRowOk = true := rfl
#print axioms firstPortValues124

theorem firstPortKeys124 : firstR124.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys124

end Conjectures.Erdos.P931.FourThree
