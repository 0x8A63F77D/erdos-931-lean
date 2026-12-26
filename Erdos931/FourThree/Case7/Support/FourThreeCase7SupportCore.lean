module
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


def case7SupportWeight (a : Col 21) (m d : ℤ) : ℤ :=
  ((a.u : ℤ) + 3 * a.s + 6 * a.t) * m + ((a.v : ℤ) - 2 * a.s - 2 * a.t) * d

def Case7ColumnOK (a : Col 21) : Prop :=
  a.v ≤ 11 ∧ a.v % 2 = 1 ∧ (a.u + a.s) % 2 = 0 ∧
  case7SupportWeight a 2 3 ≤ case7SupportWeight case7Top 2 3 ∧
  case7SupportWeight a 1 2 ≤ case7SupportWeight case7Top 1 2 ∧
  (case7SupportWeight a 2 3 < case7SupportWeight case7Top 2 3 ∨
    case7SupportWeight a 1 2 < case7SupportWeight case7Top 1 2)

instance (a : Col 21) : Decidable (Case7ColumnOK a) := by
  unfold Case7ColumnOK
  infer_instance

theorem case7TopParity : case7Top.v ≤ 11 ∧ case7Top.v % 2 = 1 ∧
    (case7Top.u + case7Top.s) % 2 = 0 ∧ case7Top.t = 0 := by decide

#print axioms case7TopParity

end Conjectures.Erdos.P931.FourThree
