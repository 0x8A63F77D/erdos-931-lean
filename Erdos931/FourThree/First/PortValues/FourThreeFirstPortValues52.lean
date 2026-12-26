module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues52 : firstR52.all firstRowOk = true := rfl
#print axioms firstPortValues52

theorem firstPortKeys52 : firstR52.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys52

end Conjectures.Erdos.P931.FourThree
