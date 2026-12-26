module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderPole

@[expose] public section

/-!
# Global first-order criterion on the actual parameter line

All finite orders sum with the order at infinity of the same
nonzero rational n-differential. The common marks and poles are
actual root sets of the normalized maps. One exceptional finite
point plus infinity is the entire loss budget.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {ι : Type*} {n : ℕ}

theorem mapInfinity (F : InfinityPoleMap K) : infinityOrder F.map = -((F.M:ℤ)-F.Q) := rfl

theorem mapPositive (F : InfinityPoleMap K) : 0 < (F.M:ℤ)-F.Q := by
  have h := F.degree_lt
  unfold InfinityPoleMap.M InfinityPoleMap.Q
  omega

def admissible (k l : ℕ) (m d : ℤ) (A B : ℕ) (s : Finset ι) (c : ι → Col n) (top : Col n) :=
  weight k l top m d < (((k:ℤ)-1)*(n:ℤ)-(k:ℤ)*(A:ℤ))*m-((l:ℤ)*(B:ℤ))*d ∧
  ∀ i ∈ s, weight k l (c i) m d < weight k l top m d

section
variable [IsAlgClosed K]

theorem divisorContradiction (ψ : RatFunc K) (hψ : ψ ≠ 0)
    (s : Finset K) (hs : finiteSupport ψ ⊆ s)
    (x y m d j : K → ℤ) (k l A B n mi di : ℤ) (hn : 0 ≤ n)
    (hx : ∑ a ∈ s, x a = k * (mi + ∑ a ∈ s, m a))
    (hy : ∑ a ∈ s, y a = l * (di + ∑ a ∈ s, d a))
    (hj : ∑ a ∈ s, j a ≤ 1)
    (finite : ∀ a ∈ s, k*A*m a + l*B*d a - A*x a - B*y a - n*j a ≤ finiteOrder ψ a)
    (inf : k*A*mi + l*B*di - n < infinityOrder ψ - 2*n) : False := by
  have h := Finset.sum_le_sum finite
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [hx,hy] at h
  have z := divisor_sum ψ hψ s hs
  nlinarith only [h,z,inf,mul_le_mul_of_nonneg_left hj hn]


end

variable [CharZero K] [DecidableEq K]

theorem criterion [IsAlgClosed K] (I J : Finset K) (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional I J F G).card ≤ 1)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (l : ι → Col n) (c : Col n)
    (ht : TaylorOK I J A B (withTop s) (plus 1 w) (plus c l))
    (hw : admissible I.card J.card ((F.M:ℤ)-F.Q) ((G.M:ℤ)-G.Q) A B s l c)
    (hfin : ∀ a ∈ F.poles, admissible I.card J.card (pole F a) (pole G a) A B s l c) : False := by
  let ψ := coefficient I J F.map G.map (withTop s) (plus 1 w) (plus c l)
  obtain ⟨nz,e⟩ := infinityCoefficient I J (mapPositive F) (mapPositive G) (mapNe F)
    (mapNe G) (mapInfinity F) (mapInfinity G) c s w l hw.2
  let T := finiteSupport ψ ∪ F.poles ∪ F.marks I ∪ G.marks J ∪ exceptional I J F G
  have u : F.poles ⊆ T := by unfold T; grind
  have v : G.poles ⊆ T := hp ▸ u
  have x : F.marks I ⊆ T := by unfold T; grind
  have y : G.marks J ⊆ T := by unfold T; grind
  have q : finiteSupport ψ ⊆ T := by unfold T; grind
  apply divisorContradiction ψ nz T q (fun a => mult F I a) (fun a => mult G J a)
    (fun a => pole F a) (fun a => pole G a) (fun a => if a ∈ exceptional I J F G then 1 else 0)
    I.card J.card A B n ((F.M:ℤ)-F.Q) ((G.M:ℤ)-G.Q) (by positivity)
  · rw [← Nat.cast_sum,← Nat.cast_sum,multTotal F _ _ x,poleTotal F _ u]
    push_cast
    ring
  · rw [← Nat.cast_sum,← Nat.cast_sum,multTotal G _ _ y,poleTotal G _ v]
    push_cast
    ring
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast le_trans (Finset.card_le_card (show T.filter (· ∈ exceptional I J F G) ⊆
      exceptional I J F G from fun _ h => (Finset.mem_filter.mp h).2)) hj
  · intro a _
    by_cases ha : a ∈ F.poles
    · have hb : a ∈ G.poles := hp ▸ ha
      have t := finiteCoefficient I J a (m := pole F a) (d := pole G a)
        (by exact_mod_cast (polePos F a).mpr ha)
        (by exact_mod_cast (polePos G a).mpr hb) (mapNe F) (mapNe G)
        (poleOrder F a ha) (poleOrder G a hb) c s w l (hfin a ha).2 nz
      have r : a ∈ exceptional I J F G := Finset.mem_union_left _ ha
      simp only [r,↓reduceIte,mul_one]
      unfold ψ
      nlinarith only [t,(hfin a ha).1,show (0:ℤ) ≤ A * (mult F I a:ℤ) by positivity,
        show (0:ℤ) ≤ B * (mult G J a:ℤ) by positivity]
    have hb : a ∉ G.poles := hp ▸ ha
    rw [Nat.eq_zero_of_not_pos (mt (polePos F a).mp ha),
      Nat.eq_zero_of_not_pos (mt (polePos G a).mp hb)]
    simp only [Nat.cast_zero,mul_zero,zero_add,zero_sub,← neg_mul]
    exact finiteAway I J F G a ha hb A B _ _ _ ht nz
  unfold ψ
  rw [e]
  nlinarith only [hw.1]


theorem sameSlope (k l : ℕ) {M D m d : ℤ} (hM : 0 < M) (hm : 0 < m) (h : d*M = D*m)
    {A B : ℕ} {s : Finset ι} {c : ι → Col n} {top : Col n}
    (hw : admissible k l M D A B s c top) : admissible k l m d A B s c top := by
  have eq (v : Col n) : weight k l v m d * M = weight k l v M D * m := by
    unfold weight
    linear_combination ((v.v:ℤ)-((l:ℤ)-1)*v.s) * h
  constructor
  · apply lt_of_mul_lt_mul_right _ hM.le
    rw [eq,show ((((k:ℤ)-1)*(n:ℤ)-(k:ℤ)*(A:ℤ))*m-((l:ℤ)*(B:ℤ))*d)*M =
        ((((k:ℤ)-1)*(n:ℤ)-(k:ℤ)*(A:ℤ))*M-((l:ℤ)*(B:ℤ))*D)*m by
      linear_combination -((l:ℤ)*(B:ℤ))*h]
    exact mul_lt_mul_of_pos_right hw.1 hm
  intro i hi
  apply lt_of_mul_lt_mul_right _ hM.le
  rw [eq,eq]
  exact mul_lt_mul_of_pos_right (hw.2 i hi) hm

theorem slopeCriterion [IsAlgClosed K] (I J : Finset K) (F G : InfinityPoleMap K)
    (hp : F.poles = G.poles) (hj : (exceptional I J F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n) (top : Col n)
    (ht : TaylorOK I J A B (withTop s) (plus 1 w) (plus top c))
    (hw : admissible I.card J.card F.M G.M A B s c top) : False := by
  have hM : 0 < (F.M:ℤ) := by exact_mod_cast F.M_pos
  exact criterion I J F G hp hj A B s w c top ht
    (sameSlope I.card J.card hM (mapPositive F) hinf hw)
    (fun a ha => sameSlope I.card J.card hM (by exact_mod_cast (polePos F a).mpr ha) (hfin a ha) hw)

#print axioms divisorContradiction
#print axioms criterion
#print axioms slopeCriterion
end
end Conjectures.Erdos.P931.GeneralFirstOrder

