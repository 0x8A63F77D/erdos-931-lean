module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues115 : firstR115.all firstRowOk = true := rfl
#print axioms firstPortValues115

theorem firstPortKeys115 : firstR115.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys115

end Conjectures.Erdos.P931.FourThree
