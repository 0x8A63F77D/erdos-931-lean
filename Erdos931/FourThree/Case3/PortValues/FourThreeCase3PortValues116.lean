module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues116 : case3R116.all case3RowOk = true := rfl
#print axioms case3PortValues116

theorem case3PortKeys116 : case3R116.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys116

end Conjectures.Erdos.P931.FourThree
