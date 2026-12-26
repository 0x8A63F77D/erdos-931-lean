module
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


def case4SupportWeight (a : Col 21) (m d : ℤ) : ℤ :=
  ((a.u : ℤ) + 3 * a.s + 6 * a.t) * m + ((a.v : ℤ) - 2 * a.s - 2 * a.t) * d

def Case4ColumnOK (a : Col 21) : Prop :=
  a.v ≤ 11 ∧ a.v % 2 = 1 ∧ (a.u + a.s) % 2 = 0 ∧
  case4SupportWeight a 3 4 < case4SupportWeight case4Top 3 4

instance (a : Col 21) : Decidable (Case4ColumnOK a) := by
  unfold Case4ColumnOK
  infer_instance

theorem case4TopParity : case4Top.v ≤ 11 ∧ case4Top.v % 2 = 1 ∧
    (case4Top.u + case4Top.s) % 2 = 0 ∧ case4Top.t = 0 := by decide

#print axioms case4TopParity

end Conjectures.Erdos.P931.FourThree
