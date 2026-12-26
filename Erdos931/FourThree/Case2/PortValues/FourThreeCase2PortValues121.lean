module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues121 : case2R121.all case2RowOk = true := rfl
#print axioms case2PortValues121

theorem case2PortKeys121 : case2R121.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys121

end Conjectures.Erdos.P931.FourThree
