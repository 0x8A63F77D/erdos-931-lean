module
public import Conjectures.Erdos.P931.GlobalTripleWitnessBridge

@[expose] public section

/-! Fixed rational certificate interface for one internal slope. -/
namespace Conjectures.Erdos.P931
open JetThirdCore
noncomputable section
def CertifiedTripleSlope (z : ℚ) : Prop :=
  ∃ gs : List ZJetGroup, tripleZWeightsOK gs ∧
    tripleFiniteRowsOK (gs.map ZJetGroup.toQ) ∧
    (∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ)=z → triplePoleOK gs m n)

theorem tripleFiniteRows_from_contracted (gs : List ZJetGroup)
    (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (gs.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) :
    tripleFiniteRowsOK (gs.map ZJetGroup.toQ) := by
  apply tripleFiniteRows_from_covered gs
  intro t u v c hi hj hm hn ht hc
  rw [fullTaylor_factor]
  exact hrows t u v c hi hj hm hn ht hc


end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.tripleFiniteRows_from_contracted
