module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues100 : firstR100.all firstRowOk = true := rfl
#print axioms firstPortValues100

theorem firstPortKeys100 : firstR100.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys100

end Conjectures.Erdos.P931.FourThree
