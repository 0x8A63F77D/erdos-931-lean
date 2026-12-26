module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues116 : case2R116.all case2RowOk = true := rfl
#print axioms case2PortValues116

theorem case2PortKeys116 : case2R116.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys116

end Conjectures.Erdos.P931.FourThree
