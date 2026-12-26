module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Q1Core
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case6SupportWeight (a : Col 19) (m d : ℤ) : ℤ :=
  ((a.u:ℤ)+3*a.s+6*a.t)*m+((a.v:ℤ)-2*a.s-2*a.t)*d

/-- At the actual resonant singleton 3/2, equality of weights is allowed
only for low columns with strictly positive t, exactly as in admissible. -/
def Case6ColumnOK (a : Col 19) : Prop :=
  a.v ≤ 9 ∧ a.v % 2 = 0 ∧ (a.u + a.s) % 2 = 0 ∧
  (case6SupportWeight a 2 3 < case6SupportWeight case6Top 2 3 ∨
    (case6SupportWeight a 2 3 = case6SupportWeight case6Top 2 3 ∧ 0 < a.t))

instance (a : Col 19) : Decidable (Case6ColumnOK a) := by
  unfold Case6ColumnOK
  infer_instance

theorem case6TopParity : case6Top.v ≤ 9 ∧ case6Top.v % 2 = 0 ∧
    (case6Top.u+case6Top.s)%2 = 0 ∧ case6Top.t = 0 := by decide

#print axioms case6TopParity
end Conjectures.Erdos.P931.FourThree
