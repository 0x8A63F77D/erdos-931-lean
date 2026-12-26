module
public import Erdos931.Foundations.P931LargeInputBound

/-! Enlarge the nonzero exceptional equation by finitely many coordinate
lines and the exceptional Belyi fibres. No small-coordinate or 0/1 cases
are silently discarded. -/

public section
noncomputable section
namespace P931.UpstreamRadical
open Polynomial

theorem official_marked_large_zero (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (m : ∀ i, MarkedModel (k i)) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ ∃ T : ℝ, 1 ≤ T ∧
      ∀ x : Fin 2 → ℤ, (∀ i, T ≤ (x i : ℝ)) →
        (∀ i, (m i).R.eval (x i : ℚ) ≠ 0) →
        (∀ i, (m i).R.eval (x i : ℚ) ≠ 1) →
        SharedBlockSupport k x →
        MvPolynomial.aeval (fun i => (x i : ℚ)) P = 0 := by
  obtain ⟨P,hP,T,U,hT,h⟩ := official_marked_large_log_bound k hk m
  refine ⟨P,hP,max T (Real.exp U+1),hT.trans (le_max_left _ _),?_⟩
  intro x hx h0 h1 hs
  by_contra hn
  have hx' : ∀ i, T ≤ (x i : ℝ) := fun i => (le_max_left _ _).trans (hx i)
  have hb := h x hx' hn h0 h1 hs
  have hpos : 0 < (x 0 : ℝ) := zero_lt_one.trans_le (hT.trans (hx' 0))
  have he : Real.exp U < (x 0 : ℝ) :=
    (lt_add_one _).trans_le ((le_max_right T _).trans (hx 0))
  have hl := (Real.lt_log_iff_exp_lt hpos).mpr he
  have h1log : 0 ≤ Real.log (x 1 : ℝ) := Real.log_nonneg (hT.trans (hx' 1))
  linarith

private theorem toMvPolynomial_ne_zero {i : Fin 2} {p : ℚ[X]} (hp : p ≠ 0) :
    p.toMvPolynomial i ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.toMvPolynomial_injective i
  rw [h, map_zero]

private theorem coordFactor_ne_zero (i : Fin 2) (n : ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) - MvPolynomial.C (n : ℚ) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (n : ℚ)+1)) h
  simp at he

/-- Full arithmetic exceptional equation for fixed lengths, covering
all positive starts, including bounded coordinates and values 0 or 1
of the auxiliary polynomial maps. -/
theorem arithmetic_exceptional_curve (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧
      ∀ x : Fin 2 → ℤ, (∀ i, 1 ≤ x i) → SharedBlockSupport k x →
        MvPolynomial.aeval (fun i => (x i : ℚ)) P = 0 := by
  classical
  let m : ∀ i, MarkedModel (k i) := fun i => Classical.choice (markedModel_exists (k i))
  obtain ⟨P,hP,T,_,h⟩ := official_marked_large_zero k hk m
  obtain ⟨B,hB⟩ := exists_nat_ge T
  let W : MvPolynomial (Fin 2) ℚ :=
    ∏ i : Fin 2, ∏ n ∈ Finset.range (B+1), (MvPolynomial.X i - MvPolynomial.C (n : ℚ))
  have hW : W ≠ 0 := by
    unfold W
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Finset.prod_ne_zero_iff.mpr (fun n _ => coordFactor_ne_zero i n))
  let F : MvPolynomial (Fin 2) ℚ :=
    ∏ i : Fin 2, ((m i).R.toMvPolynomial i) * (((m i).R - 1).toMvPolynomial i)
  have hF : F ≠ 0 := by
    unfold F
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    refine mul_ne_zero (toMvPolynomial_ne_zero (ne_zero_of_natDegree_gt (m i).R_pos))
      (toMvPolynomial_ne_zero ?_)
    intro hn
    have he : (m i).R = 1 := sub_eq_zero.mp hn
    have hp := (m i).R_pos
    rw [he, Polynomial.natDegree_one] at hp
    exact (Nat.lt_irrefl 0) hp
  refine ⟨P*W*F,mul_ne_zero (mul_ne_zero hP hW) hF,?_⟩
  intro x hx hs
  by_cases hbad : ∃ i, (m i).R.eval (x i : ℚ) = 0 ∨
      (m i).R.eval (x i : ℚ) = 1
  · obtain ⟨i,hi⟩ := hbad
    have hF0 : MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0 := by
      unfold F
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [map_mul]
      simp only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_toMvPolynomial,
        Polynomial.eval_sub, Polynomial.eval_one]
      rcases hi with hi | hi <;> simp [hi]
    rw [map_mul,hF0,mul_zero]
  · have h0 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 0 := fun i hi => hbad ⟨i,Or.inl hi⟩
    have h1 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 1 := fun i hi => hbad ⟨i,Or.inr hi⟩
    by_cases hlarge : ∀ i, T ≤ (x i : ℝ)
    · rw [map_mul,map_mul,h x hlarge h0 h1 hs,zero_mul,zero_mul]
    · obtain ⟨i,hi⟩ := not_forall.mp hlarge
      have hxle : (x i : ℝ) ≤ (B : ℝ) := (le_of_not_ge hi).trans hB
      have hxle' : x i ≤ (B : ℤ) := by exact_mod_cast hxle
      have hn : (x i).toNat < B+1 := by
        have hi' := hx i
        omega
      have hW0 : MvPolynomial.aeval (fun i => (x i : ℚ)) W = 0 := by
        unfold W
        rw [map_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [map_prod]
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        have hi' := Int.toNat_of_nonneg (show 0 ≤ x i from (le_trans (by decide : (0:ℤ) ≤ 1) (hx i)))
        apply sub_eq_zero.mpr
        calc
          (x i : ℚ) = (((x i).toNat : ℤ) : ℚ) :=
            congrArg (fun z : ℤ => (z : ℚ)) hi'.symm
          _ = ((x i).toNat : ℚ) := Int.cast_natCast _
      rw [map_mul,map_mul,hW0,mul_zero,zero_mul]

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.official_marked_large_zero
#print axioms P931.UpstreamRadical.arithmetic_exceptional_curve
