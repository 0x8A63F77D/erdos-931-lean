module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues53 : firstR53.all firstRowOk = true := rfl
#print axioms firstPortValues53

theorem firstPortKeys53 : firstR53.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys53

end Conjectures.Erdos.P931.FourThree
