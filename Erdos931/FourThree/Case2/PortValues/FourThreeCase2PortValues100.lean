module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues100 : case2R100.all case2RowOk = true := rfl
#print axioms case2PortValues100

theorem case2PortKeys100 : case2R100.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys100

end Conjectures.Erdos.P931.FourThree
