module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues56 : case3R56.all case3RowOk = true := rfl
#print axioms case3PortValues56

theorem case3PortKeys56 : case3R56.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys56

end Conjectures.Erdos.P931.FourThree
