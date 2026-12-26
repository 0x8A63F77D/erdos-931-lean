module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues45 : firstR45.all firstRowOk = true := rfl
#print axioms firstPortValues45

theorem firstPortKeys45 : firstR45.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys45

end Conjectures.Erdos.P931.FourThree
