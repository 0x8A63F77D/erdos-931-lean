module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues127 : case3R127.all case3RowOk = true := rfl
#print axioms case3PortValues127

theorem case3PortKeys127 : case3R127.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys127

end Conjectures.Erdos.P931.FourThree
