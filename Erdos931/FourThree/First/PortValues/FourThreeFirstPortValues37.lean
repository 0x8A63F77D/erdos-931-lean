module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues37 : firstR37.all firstRowOk = true := rfl
#print axioms firstPortValues37

theorem firstPortKeys37 : firstR37.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys37

end Conjectures.Erdos.P931.FourThree
