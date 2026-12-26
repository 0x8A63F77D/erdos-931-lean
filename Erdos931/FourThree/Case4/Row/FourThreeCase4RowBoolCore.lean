module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Value

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BoolAndTrue {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]
  rfl

#print axioms case4BoolAndTrue

end Conjectures.Erdos.P931.FourThree
