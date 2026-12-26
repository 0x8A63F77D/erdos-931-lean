module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues113 : case2R113.all case2RowOk = true := rfl
#print axioms case2PortValues113

theorem case2PortKeys113 : case2R113.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys113

end Conjectures.Erdos.P931.FourThree
