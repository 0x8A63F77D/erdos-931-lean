module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues64 : case3R64.all case3RowOk = true := rfl
#print axioms case3PortValues64

theorem case3PortKeys64 : case3R64.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys64

end Conjectures.Erdos.P931.FourThree
