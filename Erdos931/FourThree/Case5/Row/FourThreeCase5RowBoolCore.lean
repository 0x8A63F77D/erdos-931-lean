module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Value

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BoolAndTrue {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]
  rfl

#print axioms case5BoolAndTrue

end Conjectures.Erdos.P931.FourThree
