module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues123 : case3R123.all case3RowOk = true := rfl
#print axioms case3PortValues123

theorem case3PortKeys123 : case3R123.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys123

end Conjectures.Erdos.P931.FourThree
