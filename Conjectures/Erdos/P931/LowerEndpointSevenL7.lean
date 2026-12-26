module
public import Conjectures.Erdos.P931.LowerEndpointSevenResidues
public import Conjectures.Erdos.P931.UpperEndpointEqualReverseCapacity

/-! The manuscript's L7 inequality on the actual marked fibres. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial UpperEndpoint
open scoped BigOperators
noncomputable section

theorem sevenAverage_re (F : RatFunc ℂ) (w : ℂ → ℂ) (j : ℕ) :
    (sevenAverage F w (j:ℂ)).re =
      (F.num.natDegree:ℝ)⁻¹ *
        ∑ a∈markedFibre F j, ((markedMultiplicity F j a:ℂ)*w a).re := by
  unfold sevenAverage markedFibre markedMultiplicity
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← Complex.coe_reAddGroupHom,map_sum]
  simp only [Complex.coe_reAddGroupHom,Complex.mul_re]

theorem sevenH_mid_bound {F G : RatFunc ℂ} (D : SevenTraceData F G)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) :
    -1/20 ≤ (D.H.eval 3).re := by
  have hM : 0<(F.num.natDegree:ℝ) := by exact_mod_cast (show 0<F.num.natDegree by omega)
  have hpoint : ∀ a∈markedFibre F 3,
      -(1/20:ℝ)*(markedMultiplicity F 3 a:ℝ) ≤
        ((markedMultiplicity F 3 a:ℂ)*(D.c/360*endpointEulerAt G a)).re := by
    intro a ha
    have hpos := markedMultiplicity_pos_of_mem F 3 a ha hFroots hF
    have hmult : (1:ℝ)≤(markedMultiplicity F 3 a:ℝ) := by exact_mod_cast hpos
    have hr : a∈(F.num-C (3:ℂ)*F.denom).roots := Multiset.mem_toFinset.mp ha
    by_cases h : ∃ i : ℕ,i<3 ∧ a∈(G.num-C (i:ℂ)*G.denom).roots
    · obtain ⟨i,hi,hir⟩ := h
      change _ ≤ ((rootMultiplicity a (F.num-C (3:ℂ)*F.denom):ℂ)*
        (D.c/360*endpointEulerAt G a)).re
      have hz := D.signed 3 (by decide) i hi a hr hir
      norm_num only [Nat.cast_ofNat] at hz
      rw [hz]
      interval_cases i <;> norm_num [sevenResidueWeight,Nat.choose,Complex.div_re] <;> linarith
    · have he := (D.exclusive_zero 3 (by decide) a hr h).2.2.2
      rw [he]
      simp only [mul_zero,Complex.zero_re]
      linarith
  have hh := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,markedMultiplicity_sumReal F 3 hFroots hF] at hh
  rw [show (3:ℂ)=((3:ℕ):ℂ) by norm_num,D.Heval,sevenAverage_re]
  have hm := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hM.le)
  rw [← mul_assoc,mul_comm ((F.num.natDegree:ℝ)⁻¹) (-(1/20:ℝ)),mul_assoc,
    inv_mul_cancel₀ hM.ne',mul_one] at hm
  linarith

theorem sevenH_two_bound {F G : RatFunc ℂ} (D : SevenTraceData F G)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) (j : ℕ) (hj : j=1 ∨ j=5) :
    (D.H.eval (j:ℂ)).re≤1/3 := by
  have hM : 0<(F.num.natDegree:ℝ) := by exact_mod_cast (show 0<F.num.natDegree by omega)
  have hj6 : j≤6 := by omega
  have hpoint : ∀ a∈markedFibre F j,
      ((markedMultiplicity F j a:ℂ)*(D.c/360*endpointEulerAt G a)).re ≤
        (1/3:ℝ)*(markedMultiplicity F j a:ℝ) := by
    intro a ha
    have hpos := markedMultiplicity_pos_of_mem F j a ha hFroots hF
    have hmult : (1:ℝ)≤(markedMultiplicity F j a:ℝ) := by exact_mod_cast hpos
    have hr : a∈(F.num-C (j:ℂ)*F.denom).roots := Multiset.mem_toFinset.mp ha
    by_cases h : ∃ i : ℕ,i<3 ∧ a∈(G.num-C (i:ℂ)*G.denom).roots
    · obtain ⟨i,hi,hir⟩ := h
      change ((rootMultiplicity a (F.num-C (j:ℂ)*F.denom):ℂ)*
        (D.c/360*endpointEulerAt G a)).re ≤ _
      rw [D.signed j hj6 i hi a hr hir]
      rcases hj with rfl|rfl <;> interval_cases i <;>
        norm_num [sevenResidueWeight,Nat.choose,Complex.div_re] <;> linarith
    · have he := (D.exclusive_zero j hj6 a hr h).2.2.2
      rw [he]
      simp only [mul_zero,Complex.zero_re]
      linarith
  have hh := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,markedMultiplicity_sumReal F j hFroots hF] at hh
  rw [D.Heval,sevenAverage_re]
  have hm := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hM.le)
  rw [← mul_assoc,mul_comm ((F.num.natDegree:ℝ)⁻¹) (1/3:ℝ),mul_assoc,
    inv_mul_cancel₀ hM.ne',mul_one] at hm
  exact hm

theorem quadratic_mean_diff (P : ℂ[X]) (hp : P.natDegree≤2) :
    (P.eval 1+P.eval 5)/2-P.eval 3=4*P.coeff 2 := by
  rw [eval_eq_sum_range' (by omega : P.natDegree<3) 1,
    eval_eq_sum_range' (by omega : P.natDegree<3) 5,
    eval_eq_sum_range' (by omega : P.natDegree<3) 3]
  norm_num [Finset.sum_range_succ]
  ring

/-- L7: the true leading-coefficient ratio has squared real value
at least 4/69. No positivity sign choice is made in this bound. -/
theorem actualSeven_L7 {F G : RatFunc ℂ} (D : SevenTraceData F G)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hFre : conjRat F=F) (hGre : conjRat G=G) :
    (4/69:ℝ) ≤ (G.num.leadingCoeff/F.num.leadingCoeff^2).re^2 := by
  let a := G.num.leadingCoeff/F.num.leadingCoeff^2
  have ha := (sevenRatios_real F G hFre hGre).1
  have hF0 : F.num≠0 := by intro h; rw [h,natDegree_zero] at hF; omega
  have hG0 : G.num≠0 := by intro h; rw [h,natDegree_zero] at hG; omega
  have ha0 : a≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr hG0)
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hF0))
  have har : a=(a.re:ℂ) := by apply Complex.ext <;> simp [a,ha]
  have harn : a.re≠0 := by intro h; apply ha0; rw [har,h,Complex.ofReal_zero]
  have hh := quadratic_mean_diff D.H D.Hdeg
  rw [D.Hcoeff] at hh
  change _ = 4*(1/(180*a^2)) at hh
  rw [har] at hh
  have hr := congrArg Complex.re hh
  have heleft : ((D.H.eval 1+D.H.eval 5)/2-D.H.eval 3).re =
      ((D.H.eval 1).re+(D.H.eval 5).re)/2-(D.H.eval 3).re := by
    simp
  have heright : (4*(1/(180*(a.re:ℂ)^2))).re=1/(45*a.re^2) := by
    norm_cast
    ring
  rw [heleft,heright] at hr
  have h0 := sevenH_mid_bound D hFroots hF
  have h1 := sevenH_two_bound D hFroots hF 1 (Or.inl rfl)
  have h5 := sevenH_two_bound D hFroots hF 5 (Or.inr rfl)
  have hu : 1/(45*a.re^2)≤(23/60:ℝ) := by
    norm_num at h1 h5
    linarith only [h0,h1,h5,hr]
  have hpos : 0<(45:ℝ)*a.re^2 := by positivity
  have hh := (div_le_iff₀ hpos).mp hu
  change _ ≤ a.re^2
  nlinarith only [hh]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenH_mid_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenH_two_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualSeven_L7
