module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues57 : firstR57.all firstRowOk = true := rfl
#print axioms firstPortValues57

theorem firstPortKeys57 : firstR57.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys57

end Conjectures.Erdos.P931.FourThree
