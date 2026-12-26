module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues60 : firstR60.all firstRowOk = true := rfl
#print axioms firstPortValues60

theorem firstPortKeys60 : firstR60.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys60

end Conjectures.Erdos.P931.FourThree
