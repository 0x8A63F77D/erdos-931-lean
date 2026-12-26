module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues44 : firstR44.all firstRowOk = true := rfl
#print axioms firstPortValues44

theorem firstPortKeys44 : firstR44.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys44

end Conjectures.Erdos.P931.FourThree
