module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues37 : case2R37.all case2RowOk = true := rfl
#print axioms case2PortValues37

theorem case2PortKeys37 : case2R37.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys37

end Conjectures.Erdos.P931.FourThree
