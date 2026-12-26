module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Value

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A structural conjunction of two exact checked Booleans.
No simplifier matching on dependent decision terms is used. -/
theorem case6BoolAndTrue {a b : Bool} (ha : a=true) (hb : b=true) :
    (a && b) = true := by
  rw [ha,hb]
  rfl

#print axioms case6BoolAndTrue
end Conjectures.Erdos.P931.FourThree
