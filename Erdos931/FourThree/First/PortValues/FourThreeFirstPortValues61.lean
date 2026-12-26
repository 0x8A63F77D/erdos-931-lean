module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues61 : firstR61.all firstRowOk = true := rfl
#print axioms firstPortValues61

theorem firstPortKeys61 : firstR61.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys61

end Conjectures.Erdos.P931.FourThree
