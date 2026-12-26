module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues116 : firstR116.all firstRowOk = true := rfl
#print axioms firstPortValues116

theorem firstPortKeys116 : firstR116.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys116

end Conjectures.Erdos.P931.FourThree
