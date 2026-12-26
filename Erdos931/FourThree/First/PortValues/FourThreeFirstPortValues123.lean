module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues123 : firstR123.all firstRowOk = true := rfl
#print axioms firstPortValues123

theorem firstPortKeys123 : firstR123.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys123

end Conjectures.Erdos.P931.FourThree
