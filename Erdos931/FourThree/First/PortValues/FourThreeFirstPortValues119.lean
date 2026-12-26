module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues119 : firstR119.all firstRowOk = true := rfl
#print axioms firstPortValues119

theorem firstPortKeys119 : firstR119.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys119

end Conjectures.Erdos.P931.FourThree
