module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues120 : firstR120.all firstRowOk = true := rfl
#print axioms firstPortValues120

theorem firstPortKeys120 : firstR120.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys120

end Conjectures.Erdos.P931.FourThree
