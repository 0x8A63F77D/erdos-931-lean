module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues43 : firstR43.all firstRowOk = true := rfl
#print axioms firstPortValues43

theorem firstPortKeys43 : firstR43.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys43

end Conjectures.Erdos.P931.FourThree
