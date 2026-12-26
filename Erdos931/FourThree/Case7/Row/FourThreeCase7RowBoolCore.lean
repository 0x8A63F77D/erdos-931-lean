module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Value

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BoolAndTrue {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]
  rfl

#print axioms case7BoolAndTrue

end Conjectures.Erdos.P931.FourThree
