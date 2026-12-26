module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues50 : firstR50.all firstRowOk = true := rfl
#print axioms firstPortValues50

theorem firstPortKeys50 : firstR50.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys50

end Conjectures.Erdos.P931.FourThree
