module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues114 : firstR114.all firstRowOk = true := rfl
#print axioms firstPortValues114

theorem firstPortKeys114 : firstR114.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys114

end Conjectures.Erdos.P931.FourThree
