module
public import Conjectures.Erdos.P931.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
variable {ι : Type*} {n : ℕ}

theorem sameSlope {M D m d : ℤ} (hM : 0 < M) (hm : 0 < m) (h : d*M = D*m)
    {A B : ℕ} {s : Finset ι} {l : ι → Col n} {c : Col n}
    (hw : admissible M D A B s l c) : admissible m d A B s l c := by
  have eq (v : Col n) : weight v m d * M = weight v M D * m := by
    unfold weight
    linear_combination ((v.v:ℤ)-2*v.s-2*v.t) * h
  constructor
  · apply lt_of_mul_lt_mul_right _ hM.le
    rw [eq,show ((3*(n:ℤ)-4*A)*m-3*B*d)*M = ((3*(n:ℤ)-4*A)*M-3*B*D)*m by
      linear_combination -3*(B:ℤ)*h]
    exact mul_lt_mul_of_pos_right hw.1 hm
  intro i hi
  rcases hw.2 i hi with a | ⟨a,b,t⟩
  · left
    apply lt_of_mul_lt_mul_right _ hM.le
    rw [eq,eq]
    exact mul_lt_mul_of_pos_right a hm
  right
  refine ⟨mul_right_cancel₀ hM.ne' ?_,mul_right_cancel₀ hM.ne' ?_,t⟩
  · rw [eq,eq,a]
  linear_combination 2*h + m*b

theorem slopeCriterion (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ)*F.M = (G.M:ℤ)*pole F a)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (l : ι → Col n) (c : Col n)
    (hn : 0 < n) (hc : c.t = 0)
    (ht : jets A B (withTop s) (plus 1 w) (plus c l))
    (hw : admissible F.M G.M A B s l c) : False := by
  have hM : 0 < (F.M:ℤ) := by exact_mod_cast F.M_pos
  exact criterion F G hp hj A B s w l c hn hc ht
    (sameSlope hM (mapPositive F) hinf hw)
    (fun a ha => sameSlope hM (by exact_mod_cast (polePos F a).mpr ha) (hfin a ha) hw)

#print axioms slopeCriterion
end Conjectures.Erdos.P931.FourThree
