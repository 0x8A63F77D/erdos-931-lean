module
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


def case5SupportWeight (a : Col 18) (m d : ℤ) : ℤ :=
  ((a.u : ℤ) + 3 * a.s + 6 * a.t) * m + ((a.v : ℤ) - 2 * a.s - 2 * a.t) * d

def Case5ColumnOK (a : Col 18) : Prop :=
  a.v ≤ 12 ∧ a.v % 2 = 0 ∧ (a.u + a.s) % 2 = 0 ∧
  case5SupportWeight a 3 4 ≤ case5SupportWeight case5Top 3 4 ∧
  case5SupportWeight a 2 3 ≤ case5SupportWeight case5Top 2 3 ∧
  (case5SupportWeight a 3 4 < case5SupportWeight case5Top 3 4 ∨
    case5SupportWeight a 2 3 < case5SupportWeight case5Top 2 3)

instance (a : Col 18) : Decidable (Case5ColumnOK a) := by
  unfold Case5ColumnOK
  infer_instance

theorem case5TopParity : case5Top.v ≤ 12 ∧ case5Top.v % 2 = 0 ∧
    (case5Top.u + case5Top.s) % 2 = 0 ∧ case5Top.t = 0 := by decide

#print axioms case5TopParity

end Conjectures.Erdos.P931.FourThree
