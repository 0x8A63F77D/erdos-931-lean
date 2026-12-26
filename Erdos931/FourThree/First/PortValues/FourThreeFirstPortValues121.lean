module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues121 : firstR121.all firstRowOk = true := rfl
#print axioms firstPortValues121

theorem firstPortKeys121 : firstR121.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys121

end Conjectures.Erdos.P931.FourThree
