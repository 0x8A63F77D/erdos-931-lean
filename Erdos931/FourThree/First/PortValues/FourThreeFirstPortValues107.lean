module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues107 : firstR107.all firstRowOk = true := rfl
#print axioms firstPortValues107

theorem firstPortKeys107 : firstR107.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys107

end Conjectures.Erdos.P931.FourThree
