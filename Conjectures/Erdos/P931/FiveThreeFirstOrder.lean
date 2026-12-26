module
public import Conjectures.Erdos.P931.FiveThreeLocal

@[expose] public section

/-!
# Global first-order interpolation criterion (Proposition 5.1) for five-plus-three

Stage B (part 2): combines the local order estimates of `FiveThreeLocal.lean`
with `ParameterLine.divisor_sum` and `RationalMapRamification.InfinityPoleMap`
to prove:
1. `firstOrder_divisor_ineq`: the global divisor inequality `eq:firstdivisor`
   for arbitrary finite distinct label sets `I, J`, any `SlopeCase` with
   `c.k = I.card, c.l = J.card`, and any `AuxPoly` satisfying strict leading
   dominance and the finite coprime Taylor conditions `hJets`. Per-pole slope
   ratios may vary across the certified cell.
2. `firstOrder_genus_zero_false`: immediate contradiction when `j_* ≤ 2 - b`
   and `c.certified` holds (since `m_∞ = F.M - F.Q > 0` already makes the
   pole-margin sum strictly positive).
3. Concrete centered label sets `labelsFive = {-4, -2, 0, 2, 4}` and
   `labelsThree = {-2, 0, 2}` with exact derivatives `64, -96, 384`, `-4, 8`,
   and reflection symmetry `H'(-i) = H'(i)`, `L'(-j) = L'(j)`.
4. `fiveThree_firstOrder_excludes` and `fiveThree_no_nonint_slope_of_witnesses`,
   leaving ONLY the finite interpolation polynomial witnesses as the remaining
   input (Stage C) and `z = 2` for the separate integer-ratio argument.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

section GlobalDivisor

variable [CharZero K] [IsAlgClosed K] [DecidableEq K]

/-- Multiplicity of `a` in the unique fiber of `I` containing it (zero outside `F.marks I`). -/
def markMult (F : InfinityPoleMap K) (I : Finset K) (a : K) : ℕ :=
  if h : ∃ c ∈ I, a ∈ F.fiberSet c then rootMultiplicity a (F.fiberPoly h.choose) else 0

omit [CharZero K] [IsAlgClosed K] in
theorem markMult_eq_of_mem_fiber (F : InfinityPoleMap K) (I : Finset K)
    {a c : K} (hc : c ∈ I) (ha : a ∈ F.fiberSet c) :
    markMult F I a = rootMultiplicity a (F.fiberPoly c) := by
  have hex : ∃ d ∈ I, a ∈ F.fiberSet d := ⟨c, hc, ha⟩
  unfold markMult
  rw [dite_eq_left hex]
  have hd := hex.choose_spec
  by_cases heq : hex.choose = c
  · rw [heq]
  · exact absurd ha (Finset.disjoint_left.mp (F.fiberSet_disjoint heq) hd.2)

omit [CharZero K] in
theorem sum_markMult_marks (F : InfinityPoleMap K) (I : Finset K) :
    ∑ a ∈ F.marks I, markMult F I a = I.card * F.M := by
  rw [InfinityPoleMap.marks, Finset.sum_biUnion (F.pairwise_fibers I)]
  have hfiber : ∀ c ∈ I, ∑ a ∈ F.fiberSet c, markMult F I a = F.M := by
    intro c hc
    calc
      ∑ a ∈ F.fiberSet c, markMult F I a
        = ∑ a ∈ F.fiberSet c, rootMultiplicity a (F.fiberPoly c) :=
          Finset.sum_congr rfl fun a ha => markMult_eq_of_mem_fiber F I hc ha
      _ = F.M := F.fiber_count c
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

omit [CharZero K] in
theorem sum_markMult_subset_le (F : InfinityPoleMap K) (I : Finset K)
    {T : Finset K} (hT : T ⊆ F.marks I) :
    ∑ a ∈ T, markMult F I a ≤ I.card * F.M := by
  rw [← sum_markMult_marks F I]
  exact Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => Nat.zero_le _

omit [CharZero K] in
/-- Sum of finite pole multiplicities equals `F.Q = deg F.denom`. -/
theorem sum_pole_mult (F : InfinityPoleMap K) :
    ∑ q ∈ F.poles, rootMultiplicity q F.map.denom = F.Q :=
  rootMultiplicity_sum F.map.denom F.poles fun _ ha => Multiset.mem_toFinset.mpr ha

/-- Proposition 5.1 (`eq:firstdivisor`) on `ℙ¹` for arbitrary finite distinct
label sets `I, J` and rational maps with common poles (including `∞`).
Per-pole ratios `d_Q / m_Q` may vary freely within the cell `c`. -/
theorem firstOrder_divisor_ineq (I J : Finset K) (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (c : SlopeCase) (hk : c.k = I.card) (hl : c.l = J.card)
    (P : AuxPoly K) (m₀ : Mono3)
    (hm₀ : m₀ ∈ P.supp) (hc₀ : P.coeff m₀ = 1)
    (hw₀ : m₀.weightE c.k = c.E ∧ m₀.weightH c.l = c.C)
    (hs : ∀ m ∈ P.supp, m.s ≤ c.n)
    (hlow : ∀ m ∈ P.supp, m ≠ m₀ → IsLowerMono c m)
    (hJets : ∀ i ∈ I, ∀ j ∈ J, ∀ r d x' y' : ℕ,
      0 < x' → 0 < y' → Nat.Coprime x' y' →
      let r₀ : K := ((y' : K) * ∏ t ∈ I.erase i, (i - t)) /
        ((x' : K) * ∏ t ∈ J.erase j, (j - t))
      (X - C r₀) ^ ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ∣
        P.taylorZ i j r d)
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell c.left c.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell c.left c.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) :
    let jStar : ℕ := (F.marks I \ G.marks J).card + (G.marks J \ F.marks I).card
    (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℚ) *
        poleMargin c ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ))) +
      ((F.M - F.Q : ℕ) : ℚ) *
        poleMargin c (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))
      ≤ (c.n : ℚ) * ((F.b : ℚ) + (jStar : ℚ) - 2) := by
  intro jStar
  set ω := markedLogForm I F.map
  set θ := markedLogForm J G.map
  set Ψ := P.evalDiff c.n F.map G.map ω θ
  have hinf := infinityPole_evalDiff_order I J F G c hk hl P m₀ hm₀ hc₀ hw₀ hs hlow hz_inf
  have hΨ_ne : Ψ ≠ 0 := hinf.1
  set shared := F.marks I ∩ G.marks J
  set earlyOnly := F.marks I \ G.marks J
  set lateOnly := G.marks J \ F.marks I
  set U := F.poles ∪ (shared ∪ (earlyOnly ∪ lateOnly))
  set S := U ∪ finiteSupport Ψ
  have hdiv : (∑ a ∈ S, finiteOrder Ψ a) + infinityOrder Ψ = 0 :=
    divisor_sum Ψ hΨ_ne S Finset.subset_union_right
  have hdisj_ps : Disjoint F.poles shared :=
    (F.marks_disjoint_poles I).symm.mono_right Finset.inter_subset_left
  have hdisj_pe : Disjoint F.poles earlyOnly :=
    (F.marks_disjoint_poles I).symm.mono_right Finset.sdiff_subset
  have hdisj_pl : Disjoint F.poles lateOnly := by
    rw [hPoles]
    exact (G.marks_disjoint_poles J).symm.mono_right Finset.sdiff_subset
  have hdisj_se : Disjoint shared earlyOnly :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
  have hdisj_sl : Disjoint shared lateOnly :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).1
  have hdisj_el : Disjoint earlyOnly lateOnly :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hsplitU : ∑ a ∈ U, finiteOrder Ψ a =
      (∑ a ∈ F.poles, finiteOrder Ψ a) +
      (∑ a ∈ shared, finiteOrder Ψ a) +
      (∑ a ∈ earlyOnly, finiteOrder Ψ a) +
      (∑ a ∈ lateOnly, finiteOrder Ψ a) := by
    change ∑ a ∈ F.poles ∪ (shared ∪ (earlyOnly ∪ lateOnly)), finiteOrder Ψ a = _
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_ps,
          Finset.disjoint_union_right.mpr ⟨hdisj_pe, hdisj_pl⟩⟩),
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_se, hdisj_sl⟩),
      Finset.sum_union hdisj_el]
    ring
  have hrest_ge : ∑ a ∈ U, finiteOrder Ψ a ≤ ∑ a ∈ S, finiteOrder Ψ a := by
    rw [show S = U ∪ (S \ U) from (Finset.union_sdiff_of_subset Finset.subset_union_left).symm,
      Finset.sum_union Finset.disjoint_sdiff]
    have hnn : 0 ≤ ∑ a ∈ S \ U, finiteOrder Ψ a := by
      apply Finset.sum_nonneg
      intro a ha
      have hnotU : a ∉ U := (Finset.mem_sdiff.mp ha).2
      have hap : a ∉ F.poles := fun h => hnotU (Finset.mem_union_left _ h)
      have haF : a ∉ F.marks I := by
        intro h
        by_cases hG : a ∈ G.marks J
        · exact hnotU (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hG⟩)))
        · exact hnotU (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hG⟩))))
      have haG : a ∉ G.marks J := by
        intro h
        by_cases hF : a ∈ F.marks I
        · exact hnotU (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hF, h⟩)))
        · exact hnotU (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hF⟩))))
      exact ordinary_evalDiff_order_ge I J F G P c.n hΨ_ne hPoles hap haF haG
    omega
  have hpole_sum : ∑ q ∈ F.poles, finiteOrder Ψ q =
      ∑ q ∈ F.poles,
        ((rootMultiplicity q F.map.denom : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) -
         (rootMultiplicity q G.map.denom : ℤ) * c.C - c.n) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact (commonPole_evalDiff_order I J F G c hk hl P m₀ hm₀ hc₀ hw₀ hs hlow
      hq (hPoles ▸ hq) (hz_fin q hq)).2
  have hshared_ge :
      -(((c.A : ℤ) * ∑ a ∈ shared, (markMult F I a : ℤ)) +
        ((c.B : ℤ) * ∑ a ∈ shared, (markMult G J a : ℤ))) ≤
      ∑ a ∈ shared, finiteOrder Ψ a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro a ha
    have haF := (Finset.mem_inter.mp ha).1
    have haG := (Finset.mem_inter.mp ha).2
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp haF
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp haG
    have hloc := shared_evalDiff_order_ge I J F G P c.n c.A c.B hs hΨ_ne hJets hi hj hai haj
    rwa [← markMult_eq_of_mem_fiber F I hi hai, ← markMult_eq_of_mem_fiber G J hj haj] at hloc
  have hearly_ge : -((earlyOnly.card : ℤ) * c.n) ≤ ∑ a ∈ earlyOnly, finiteOrder Ψ a := by
    have h1 : ∑ _ ∈ earlyOnly, -(c.n : ℤ) ≤ ∑ a ∈ earlyOnly, finiteOrder Ψ a :=
      Finset.sum_le_sum fun a ha =>
        exclusive_evalDiff_order_ge I J F G P c.n hs hΨ_ne hPoles
          (fun hp => Finset.disjoint_left.mp hdisj_pe hp ha)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hlate_ge : -((lateOnly.card : ℤ) * c.n) ≤ ∑ a ∈ lateOnly, finiteOrder Ψ a := by
    have h1 : ∑ _ ∈ lateOnly, -(c.n : ℤ) ≤ ∑ a ∈ lateOnly, finiteOrder Ψ a :=
      Finset.sum_le_sum fun a ha =>
        exclusive_evalDiff_order_ge I J F G P c.n hs hΨ_ne hPoles
          (fun hp => Finset.disjoint_left.mp hdisj_pl hp ha)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hcapF : ∑ a ∈ shared, (markMult F I a : ℤ) ≤ (c.k : ℤ) * F.M := by
    have h := sum_markMult_subset_le F I (Finset.inter_subset_left (s₂ := G.marks J))
    rw [← hk] at h
    exact_mod_cast h
  have hcapG : ∑ a ∈ shared, (markMult G J a : ℤ) ≤ (c.l : ℤ) * G.M := by
    have h := sum_markMult_subset_le G J (Finset.inter_subset_right (s₁ := F.marks I))
    rw [← hl] at h
    exact_mod_cast h
  have hsumF : (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℤ)) + ((F.M - F.Q : ℕ) : ℤ) =
      (F.M : ℤ) := by
    have h1 : (∑ q ∈ F.poles, rootMultiplicity q F.map.denom) = F.Q := sum_pole_mult F
    have hlt := F.degree_lt
    have h1' : (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℤ)) = (F.Q : ℤ) := by
      exact_mod_cast h1
    change F.map.denom.natDegree < F.map.num.natDegree at hlt
    change (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℤ)) +
      ((F.map.num.natDegree - F.map.denom.natDegree : ℕ) : ℤ) = (F.map.num.natDegree : ℤ)
    change (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℤ)) = (F.map.denom.natDegree : ℤ) at h1'
    omega
  have hsumG : (∑ q ∈ F.poles, (rootMultiplicity q G.map.denom : ℤ)) + ((G.M - G.Q : ℕ) : ℤ) =
      (G.M : ℤ) := by
    have h1 : (∑ q ∈ G.poles, rootMultiplicity q G.map.denom) = G.Q := sum_pole_mult G
    rw [← hPoles] at h1
    have hlt := G.degree_lt
    have h1' : (∑ q ∈ F.poles, (rootMultiplicity q G.map.denom : ℤ)) = (G.Q : ℤ) := by
      exact_mod_cast h1
    change G.map.denom.natDegree < G.map.num.natDegree at hlt
    change (∑ q ∈ F.poles, (rootMultiplicity q G.map.denom : ℤ)) +
      ((G.map.num.natDegree - G.map.denom.natDegree : ℕ) : ℤ) = (G.map.num.natDegree : ℤ)
    change (∑ q ∈ F.poles, (rootMultiplicity q G.map.denom : ℤ)) = (G.map.denom.natDegree : ℤ) at h1'
    omega
  have hpole_sum_eval :
      (∑ q ∈ F.poles,
        ((rootMultiplicity q F.map.denom : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) -
         (rootMultiplicity q G.map.denom : ℤ) * c.C - c.n)) +
      (((F.M - F.Q : ℕ) : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) - ((G.M - G.Q : ℕ) : ℤ) * c.C + c.n) =
      (F.M : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) - (G.M : ℤ) * c.C -
        (F.poles.card : ℤ) * c.n + c.n := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [← hsumF, ← hsumG]
    ring
  have hint_ineq :
      (((c.k : ℤ) - 1) * c.n - (c.k : ℤ) * c.A - c.E) * (F.M : ℤ) -
        ((c.l : ℤ) * c.B + c.C) * (G.M : ℤ) ≤
      (c.n : ℤ) * ((F.b : ℤ) + (jStar : ℤ) - 2) := by
    have hinf_ord := hinf.2
    have hA_mul : (c.A : ℤ) * ∑ a ∈ shared, (markMult F I a : ℤ) ≤ (c.A : ℤ) * ((c.k : ℤ) * F.M) :=
      mul_le_mul_of_nonneg_left hcapF (Int.natCast_nonneg _)
    have hB_mul : (c.B : ℤ) * ∑ a ∈ shared, (markMult G J a : ℤ) ≤ (c.B : ℤ) * ((c.l : ℤ) * G.M) :=
      mul_le_mul_of_nonneg_left hcapG (Int.natCast_nonneg _)
    have hb_def : (F.b : ℤ) = (F.poles.card : ℤ) + 1 := by
      unfold InfinityPoleMap.b; push_cast; ring
    have hj_def : (jStar : ℤ) = (earlyOnly.card : ℤ) + (lateOnly.card : ℤ) := by
      change ((earlyOnly.card + lateOnly.card : ℕ) : ℤ) = _; push_cast; ring
    have hrhs_eq :
        (c.n : ℚ) * ((F.b : ℚ) + (jStar : ℚ) - 2) = (c.n : ℚ) * ((F.b : ℚ) + (jStar : ℚ) - 2) := rfl
    have hrhs_int :
        (c.n : ℤ) * ((F.b : ℤ) + (jStar : ℤ) - 2) =
          (F.poles.card : ℤ) * c.n + (earlyOnly.card : ℤ) * c.n + (lateOnly.card : ℤ) * c.n - c.n := by
      rw [hb_def, hj_def]; ring
    have hlhs_int :
        (((c.k : ℤ) - 1) * c.n - (c.k : ℤ) * c.A - c.E) * (F.M : ℤ) -
          ((c.l : ℤ) * c.B + c.C) * (G.M : ℤ) =
        ((F.M : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) - (G.M : ℤ) * c.C) -
          ((c.A : ℤ) * ((c.k : ℤ) * F.M) + (c.B : ℤ) * ((c.l : ℤ) * G.M)) := by
      ring
    clear hrhs_eq
    linarith [hdiv, hrest_ge, hsplitU, hpole_sum, hshared_ge, hearly_ge, hlate_ge,
      hinf_ord, hpole_sum_eval, hA_mul, hB_mul, hrhs_int, hlhs_int]
  have hq_lhs :
      (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℚ) *
        poleMargin c ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ))) +
      ((F.M - F.Q : ℕ) : ℚ) *
        poleMargin c (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ)) =
      (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) * (F.M : ℚ) -
        ((c.l : ℚ) * c.B + c.C) * (G.M : ℚ) := by
    rw [sum_poleMargin_eq F.poles c (fun q => rootMultiplicity q F.map.denom)
      (fun q => rootMultiplicity q G.map.denom)
      (fun q hq => (rootMultiplicity_pos F.map.denom_ne_zero).mpr
        ((mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hq)))]
    have hm_inf_pos : 0 < F.M - F.Q := by
      have hlt := F.degree_lt
      change F.map.denom.natDegree < F.map.num.natDegree at hlt
      change 0 < F.map.num.natDegree - F.map.denom.natDegree; omega
    have hm_inf_ne : ((F.M - F.Q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_inf_pos)
    have hinf_term :
        ((F.M - F.Q : ℕ) : ℚ) *
          poleMargin c (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ)) =
        (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) * ((F.M - F.Q : ℕ) : ℚ) -
          ((c.l : ℚ) * c.B + c.C) * ((G.M - G.Q : ℕ) : ℚ) := by
      unfold poleMargin; field_simp [hm_inf_ne]
    rw [hinf_term]
    have hsumF_q : (∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℚ)) + ((F.M - F.Q : ℕ) : ℚ) =
        (F.M : ℚ) := by exact_mod_cast hsumF
    have hsumG_q : (∑ q ∈ F.poles, (rootMultiplicity q G.map.denom : ℚ)) + ((G.M - G.Q : ℕ) : ℚ) =
        (G.M : ℚ) := by exact_mod_cast hsumG
    rw [← hsumF_q, ← hsumG_q]
    ring
  rw [hq_lhs]
  exact_mod_cast hint_ineq

/-- Genus-zero contradiction when `j_* ≤ 2 - b` and the slope cell is certified. -/
theorem firstOrder_genus_zero_false (I J : Finset K) (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks I \ G.marks J).card + (G.marks J \ F.marks I).card : ℕ) : ℤ) ≤
      2 - (F.b : ℤ))
    (c : SlopeCase) (hk : c.k = I.card) (hl : c.l = J.card) (hc : c.certified)
    (P : AuxPoly K) (m₀ : Mono3)
    (hm₀ : m₀ ∈ P.supp) (hc₀ : P.coeff m₀ = 1)
    (hw₀ : m₀.weightE c.k = c.E ∧ m₀.weightH c.l = c.C)
    (hs : ∀ m ∈ P.supp, m.s ≤ c.n)
    (hlow : ∀ m ∈ P.supp, m ≠ m₀ → IsLowerMono c m)
    (hJets : ∀ i ∈ I, ∀ j ∈ J, ∀ r d x' y' : ℕ,
      0 < x' → 0 < y' → Nat.Coprime x' y' →
      let r₀ : K := ((y' : K) * ∏ t ∈ I.erase i, (i - t)) /
        ((x' : K) * ∏ t ∈ J.erase j, (j - t))
      (X - C r₀) ^ ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ∣
        P.taylorZ i j r d)
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell c.left c.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell c.left c.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False := by
  have hineq := firstOrder_divisor_ineq I J F G hPoles c hk hl P m₀ hm₀ hc₀ hw₀ hs hlow hJets
    hz_fin hz_inf
  have hfin_nn : 0 ≤ ∑ q ∈ F.poles, (rootMultiplicity q F.map.denom : ℚ) *
      poleMargin c ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)) := by
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (Nat.cast_nonneg _) (c.positive _ hc (hz_fin q hq)).le
  have hm_inf_pos : 0 < F.M - F.Q := by
    have hlt := F.degree_lt
    change F.map.denom.natDegree < F.map.num.natDegree at hlt
    change 0 < F.map.num.natDegree - F.map.denom.natDegree; omega
  have hinf_pos : 0 < ((F.M - F.Q : ℕ) : ℚ) *
      poleMargin c (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ)) :=
    mul_pos (Nat.cast_pos.mpr hm_inf_pos) (c.positive _ hc hz_inf)
  have hE_q : (F.b : ℚ) + (((F.marks I \ G.marks J).card + (G.marks J \ F.marks I).card : ℕ) : ℚ) - 2 ≤ 0 := by
    have : (F.b : ℤ) + (((F.marks I \ G.marks J).card + (G.marks J \ F.marks I).card : ℕ) : ℤ) - 2 ≤ 0 := by
      omega
    exact_mod_cast this
  have hrhs : (c.n : ℚ) *
      ((F.b : ℚ) + (((F.marks I \ G.marks J).card + (G.marks J \ F.marks I).card : ℕ) : ℚ) - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE_q
  linarith

end GlobalDivisor

section FiveThreeLabels

/-- Centered five-element label set `I = {-4, -2, 0, 2, 4}`. -/
def labelsFive (K : Type*) [Field K] [DecidableEq K] : Finset K := {-4, -2, 0, 2, 4}

/-- Centered three-element label set `J = {-2, 0, 2}`. -/
def labelsThree (K : Type*) [Field K] [DecidableEq K] : Finset K := {-2, 0, 2}

theorem labelsFive_card [CharZero K] [DecidableEq K] : (labelsFive K).card = 5 := by
  unfold labelsFive
  repeat rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  simp

theorem labelsThree_card [CharZero K] [DecidableEq K] : (labelsThree K).card = 3 := by
  unfold labelsThree
  repeat rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  simp

theorem labelsFive_deriv_zero [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsFive K).erase 0, ((0 : K) - t) = 64 := by
  unfold labelsFive
  rw [Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert (by simp)]
  repeat rw [Finset.prod_insert (by simp; norm_num)]
  norm_num

theorem labelsFive_deriv_two [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsFive K).erase 2, ((2 : K) - t) = -96 := by
  unfold labelsFive
  rw [Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert (by simp)]
  repeat rw [Finset.prod_insert (by simp; norm_num)]
  norm_num

theorem labelsFive_deriv_four [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsFive K).erase 4, ((4 : K) - t) = 384 := by
  unfold labelsFive
  rw [Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_singleton]
  repeat rw [Finset.prod_insert (by simp; norm_num)]
  norm_num

theorem labelsFive_deriv_neg_two [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsFive K).erase (-2), ((-2 : K) - t) = -96 := by
  unfold labelsFive
  rw [Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert (by simp; norm_num)]
  repeat rw [Finset.prod_insert (by simp; norm_num)]
  norm_num

theorem labelsFive_deriv_neg_four [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsFive K).erase (-4), ((-4 : K) - t) = 384 := by
  unfold labelsFive
  rw [Finset.erase_insert (by simp; norm_num)]
  repeat rw [Finset.prod_insert (by simp; norm_num)]
  norm_num

theorem labelsThree_deriv_zero [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsThree K).erase 0, ((0 : K) - t) = -4 := by
  unfold labelsThree
  rw [Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert (by simp)]
  repeat rw [Finset.prod_insert (by simp; norm_num)]
  norm_num

theorem labelsThree_deriv_two [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsThree K).erase 2, ((2 : K) - t) = 8 := by
  unfold labelsThree
  rw [Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_insert_of_ne (by norm_num),
    Finset.erase_singleton]
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_empty]
  norm_num

theorem labelsThree_deriv_neg_two [CharZero K] [DecidableEq K] :
    ∏ t ∈ (labelsThree K).erase (-2), ((-2 : K) - t) = 8 := by
  unfold labelsThree
  rw [Finset.erase_insert (by simp; norm_num)]
  rw [Finset.prod_insert (by simp)]
  simp only [Finset.prod_singleton]
  norm_num

/-- A finite interpolation witness for a single `(5, 3)` `SlopeCase` cell.
Only the finite polynomial support, leading monomial normalization, and
coprime Taylor vanishing conditions appear here — no local series estimates. -/
def FiveThreeWitness (K : Type*) [Field K] [DecidableEq K] (c : SlopeCase) : Prop :=
  ∃ P : AuxPoly K,
    topMono53 c ∈ P.supp ∧
    P.coeff (topMono53 c) = 1 ∧
    (∀ m ∈ P.supp, m.s ≤ c.n) ∧
    (∀ m ∈ P.supp, m ≠ topMono53 c → IsLowerMono c m) ∧
    (∀ i ∈ labelsFive K, ∀ j ∈ labelsThree K, ∀ r d x' y' : ℕ,
      0 < x' → 0 < y' → Nat.Coprime x' y' →
      let r₀ : K := ((y' : K) * ∏ t ∈ (labelsFive K).erase i, (i - t)) /
        ((x' : K) * ∏ t ∈ (labelsThree K).erase j, (j - t))
      (X - C r₀) ^ ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ∣
        P.taylorZ i j r d)

/-- Specialized `(5, 3)` exclusion for a single certified cell given its finite witness. -/
theorem fiveThree_firstOrder_excludes [CharZero K] [IsAlgClosed K] [DecidableEq K]
    {c : SlopeCase} (hc : c ∈ fiveThreeCases) (hw : FiveThreeWitness K c)
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell c.left c.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell c.left c.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False := by
  have hv := fiveThree_valid hc
  have hcert : c.certified := hv.2.2.2.2.2.2.2.1
  have hk : c.k = (labelsFive K).card := by rw [hv.1, labelsFive_card]
  have hl : c.l = (labelsThree K).card := by rw [hv.2.1, labelsThree_card]
  obtain ⟨P, hm₀, hc₀, hs, hlow, hJets⟩ := hw
  exact firstOrder_genus_zero_false (labelsFive K) (labelsThree K) F G hPoles hE
    c hk hl hcert P (topMono53 c) hm₀ hc₀ (topMono53_weights hv) hs hlow hJets hz_fin hz_inf

/-- Full `(4/3, 5/2) \ {2}` exclusion conditional solely on the 12 finite
polynomial witnesses (Stage C). The integer slope `z = 2` is explicitly left
to the separate integer-ratio argument. -/
theorem fiveThree_no_nonint_slope_of_witnesses [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (hw : ∀ c ∈ fiveThreeCases, FiveThreeWitness K c)
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (z : ℚ)
    (hz_fin : ∀ q ∈ F.poles,
      (rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ) = z)
    (hz_inf : ((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ) = z)
    (hl : (4 : ℚ) / 3 < z) (hr : z < 5 / 2) (h2 : z ≠ 2) : False := by
  obtain ⟨c, hc, hz⟩ := fiveThree_cover hl hr h2
  exact fiveThree_firstOrder_excludes hc (hw c hc) F G hPoles hE
    (fun q hq => by rw [hz_fin q hq]; exact hz)
    (by rw [hz_inf]; exact hz)

end FiveThreeLabels

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.sum_markMult_marks
#print axioms Conjectures.Erdos.P931.firstOrder_divisor_ineq
#print axioms Conjectures.Erdos.P931.firstOrder_genus_zero_false
#print axioms Conjectures.Erdos.P931.labelsFive_card
#print axioms Conjectures.Erdos.P931.labelsThree_card
#print axioms Conjectures.Erdos.P931.labelsFive_deriv_zero
#print axioms Conjectures.Erdos.P931.labelsFive_deriv_two
#print axioms Conjectures.Erdos.P931.labelsFive_deriv_four
#print axioms Conjectures.Erdos.P931.labelsThree_deriv_zero
#print axioms Conjectures.Erdos.P931.labelsThree_deriv_two
#print axioms Conjectures.Erdos.P931.fiveThree_firstOrder_excludes
#print axioms Conjectures.Erdos.P931.fiveThree_no_nonint_slope_of_witnesses

