module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues59 : firstR59.all firstRowOk = true := rfl
#print axioms firstPortValues59

theorem firstPortKeys59 : firstR59.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys59

end Conjectures.Erdos.P931.FourThree
