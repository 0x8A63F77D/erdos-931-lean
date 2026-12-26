module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues122 : firstR122.all firstRowOk = true := rfl
#print axioms firstPortValues122

theorem firstPortKeys122 : firstR122.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys122

end Conjectures.Erdos.P931.FourThree
