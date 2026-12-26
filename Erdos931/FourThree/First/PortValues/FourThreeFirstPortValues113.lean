module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues113 : firstR113.all firstRowOk = true := rfl
#print axioms firstPortValues113

theorem firstPortKeys113 : firstR113.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys113

end Conjectures.Erdos.P931.FourThree
