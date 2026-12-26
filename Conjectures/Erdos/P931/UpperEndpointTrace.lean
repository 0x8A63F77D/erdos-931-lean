module
public import Conjectures.Erdos.P931.LowerEndpointLocalResidue

/-!
# Actual upper endpoint: the quadratic trace, including its coefficient

The pointwise correction (t F')²−m²F² has pole order strictly below
twice the pole order of F at each normalized common pole. The two-pole
case uses both cancellation of the highest numerator coefficient and
cancellation of the constant numerator coefficient. Newton traces of
this correction are therefore affine. This proves the unnormalized
quadratic coefficient M(c m)² with no positivity hypothesis or assumed
trace polynomial, retaining all true fibre multiplicities.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def squareCorrection (p : K[X]) (d : ℕ) (c : K) : K[X] :=
  (C c * endpointEuler p d)^2 -
    C ((c*((p.natDegree-d:ℕ):K))^2)*p^2

omit [CharZero K] in
theorem squareCorrection_factor (p : K[X]) (d : ℕ) (c : K) :
    squareCorrection p d c =
      (C c*endpointEuler p d-C (c*((p.natDegree-d:ℕ):K))*p)*
      (C c*endpointEuler p d+C (c*((p.natDegree-d:ℕ):K))*p) := by
  unfold squareCorrection
  rw [map_pow]
  ring

theorem squareCorrection_degree (p : K[X]) (d : ℕ) (c : K)
    (hp : d<p.natDegree) :
    (squareCorrection p d c).natDegree < 2*p.natDegree := by
  let A := C c*endpointEuler p d-C (c*((p.natDegree-d:ℕ):K))*p
  let B := C c*endpointEuler p d+C (c*((p.natDegree-d:ℕ):K))*p
  have hE : (C c*endpointEuler p d).natDegree ≤ p.natDegree :=
    (natDegree_C_mul_le _ _).trans_eq (endpointEuler_degree p d hp)
  have hP : (C (c*((p.natDegree-d:ℕ):K))*p).natDegree ≤ p.natDegree :=
    natDegree_C_mul_le _ _
  have hA : A.natDegree ≤ p.natDegree := by
    simpa only [A,max_self] using natDegree_sub_le_of_le hE hP
  have hB : B.natDegree ≤ p.natDegree := (natDegree_add_le _ _).trans (max_le hE hP)
  have hz : A.coeff p.natDegree = 0 := by
    simp only [A,coeff_sub,coeff_C_mul,endpointEuler_coeff,Nat.cast_sub hp.le]
    ring
  have hAlt : A.natDegree < p.natDegree := by
    by_contra! h
    have heq : A.natDegree=p.natDegree := le_antisymm hA h
    have hn : A≠0 := by
      intro he
      rw [he,natDegree_zero] at heq
      omega
    exact (leadingCoeff_ne_zero.mpr hn) (by change A.coeff A.natDegree=0; rwa [heq])
  rw [squareCorrection_factor]
  exact natDegree_mul_le.trans_lt (by omega : A.natDegree+B.natDegree<2*p.natDegree)

omit [CharZero K] in
theorem squareCorrection_constant (p : K[X]) (d : ℕ) (c : K)
    (hp : p.natDegree=2*d) :
    (squareCorrection p d c).coeff 0=0 := by
  rw [squareCorrection_factor,coeff_zero_eq_eval_zero,eval_mul]
  have hB : (C c*endpointEuler p d+C (c*((p.natDegree-d:ℕ):K))*p).coeff 0=0 := by
    simp only [coeff_add,coeff_C_mul,endpointEuler_coeff,Nat.cast_zero,zero_sub]
    rw [show p.natDegree-d=d by omega]
    ring
  have hBe : (C c*endpointEuler p d+C (c*((p.natDegree-d:ℕ):K))*p).eval 0=0 := by
    rwa [← coeff_zero_eq_eval_zero]
  rw [hBe,mul_zero]

/- Strictly smaller negative-side degree when the numerator has no constant term. -/
omit [CharZero K] in
theorem negativeDegree_drop (P : K[X]) (d : ℕ) (h0 : P.coeff 0=0) :
    (laurentNegative P d).natDegree ≤ d-1 := by
  unfold laurentNegative
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases hi : i<d
  · rw [ite_eq_left hi]
    by_cases h : i=0
    · subst i
      rw [h0,C_0,zero_mul,natDegree_zero]
      exact Nat.zero_le _
    · exact (natDegree_C_mul_X_pow_le (P.coeff i) (d-i)).trans (by omega)
  · rw [ite_eq_right hi,natDegree_zero]
    exact Nat.zero_le _

/-- Actual root-sum affine correction in both normalized pole modes.
All roots, repeated according to their genuine multiplicities, are used. -/
theorem correctionTrace_affine [IsAlgClosed K] [DecidableEq K]
    (p : K[X]) (d : ℕ) (c : K) (hp : d<p.natDegree)
    (h0 : 0<d → p.coeff 0≠0)
    (hmode : d=0 ∨ p.natDegree=2*d) :
    ∃ T : K[X], T.natDegree≤1 ∧ ∀ v,
      T.eval v =
        ∑ a∈(fibrePolynomial p d v).roots.toFinset,
          (rootMultiplicity a (fibrePolynomial p d v):K)*
            ((squareCorrection p d c).eval a/a^(2*d)) := by
  classical
  let P := squareCorrection p d c
  have hP : P.natDegree<2*p.natDegree := squareCorrection_degree p d c hp
  rcases hmode with hd|hM
  · subst d
    obtain ⟨T,hT,hEval⟩ := actualFibreTrace_degree p P 0 hp
    have ht : T.natDegree≤1 := by
      by_contra! h
      have hhi := Nat.mul_le_mul_left p.natDegree (show 2≤T.natDegree by omega)
      rw [Nat.sub_zero] at hT
      rw [Nat.mul_comm p.natDegree 2] at hhi
      exact (not_le_of_gt (hT.trans_lt hP)) hhi
    refine ⟨T,ht,?_⟩
    intro v
    rw [hEval,actualFibreTrace_eq_sum]
    simp only [Nat.mul_zero,pow_zero,div_one,P]
  · have hd : 0<d := by omega
    let U := laurentPositive P (2*d)
    let V := laurentNegative P (2*d)
    have hU : U.natDegree<2*d := (laurentPositive_degree P (2*d)).trans_lt (by omega)
    have hV : V.natDegree<2*d := (negativeDegree_drop P (2*d)
      (squareCorrection_constant p d c hM)).trans_lt (by omega)
    obtain ⟨T,hT,hEval⟩ := actualLaurentTrace_degree p U V d (h0 hd) hd hp
    have hd' : p.natDegree-d=d := by omega
    rw [hd'] at hT
    have hU'' : U.natDegree/d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
    have hV'' : V.natDegree/d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
    have hU' : U.natDegree/d≤1 := by omega
    have hV' : V.natDegree/d≤1 := by omega
    refine ⟨T,hT.trans (max_le hU' hV'),?_⟩
    intro v
    rw [hEval,actualLaurentTrace_eq_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hne := fibre_root_nonzero p d (h0 hd) hd v a (Multiset.mem_toFinset.mp ha)
    rw [← laurentSplit_eval P (2*d) a hne]

/- An equivalent pointwise expression for the correction on a genuine fibre. -/
omit [CharZero K] in
theorem squareCorrection_eval_root [DecidableEq K]
    (p : K[X]) (d : ℕ) (c v a : K) (hp : d<p.natDegree)
    (ha : a∈(fibrePolynomial p d v).roots) (hn : a^d≠0) :
    (squareCorrection p d c).eval a/a^(2*d) =
      (c*((endpointEuler p d).eval a/a^d))^2 -
        (c*((p.natDegree-d:ℕ):K))^2*v^2 := by
  have hroot := (mem_roots (fibrePolynomial_nonzero p d hp v)).mp ha
  have hval : p.eval a=v*a^d := by
    simpa only [Polynomial.IsRoot,fibrePolynomial,eval_sub,eval_mul,eval_C,
      eval_pow,eval_X,sub_eq_zero] using hroot
  simp only [squareCorrection,eval_sub,eval_pow,eval_mul,eval_C,hval]
  rw [show a^(2*d)=(a^d)^2 by rw [← pow_mul,Nat.mul_comm]]
  field_simp [hn]

/-- Actual normalized rational map. This statement is the precise
affine-error form of the corrected unnormalized trace coefficient
M(c m)² (divide by M for the normalized trace). The remaining ordered
real-field convexity argument is separate. -/
theorem actualEulerSquareTrace_affineError [IsAlgClosed K] [DecidableEq K]
    (F : RatFunc K) (c : K)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hmode : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree) :
    ∃ T : K[X], T.natDegree≤1 ∧ ∀ v,
      T.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*
            ((c*endpointEulerAt F a)^2 -
              (c*((F.num.natDegree-F.denom.natDegree:ℕ):K))^2*v^2) := by
  let d := F.denom.natDegree
  have hd : F.denom=X^d := ratFunc_denom_eq_X_pow F hroots
  have h0 : 0<d → F.num.coeff 0≠0 := ratFunc_num_constant_ne_zero F hroots
  obtain ⟨T,hT,hEval⟩ := correctionTrace_affine F.num d c hF h0 hmode
  refine ⟨T,hT,?_⟩
  intro v
  have hpoly : F.num-C v*F.denom=fibrePolynomial F.num d v := by rw [hd,fibrePolynomial]
  rw [hEval,hpoly]
  apply Finset.sum_congr rfl
  intro a ha
  have hr : a∈(fibrePolynomial F.num d v).roots := Multiset.mem_toFinset.mp ha
  have hn : a^d≠0 := by
    by_cases he : d=0
    · simp [he]
    · exact pow_ne_zero _ (fibre_root_nonzero F.num d (h0 (Nat.pos_of_ne_zero he))
        (Nat.pos_of_ne_zero he) v a hr)
  exact congrArg (fun t => (rootMultiplicity a (fibrePolynomial F.num d v):K)*t)
    (squareCorrection_eval_root F.num d c v a hF hr hn)

/- Sum the affine error using the true fibre multiplicities. The leading
coefficient is the actual number of sheets, not the number of poles. -/
omit [CharZero K] in
theorem fibreMultiplicity_sum [IsAlgClosed K] [DecidableEq K]
    (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (v : K) :
    (∑ a∈(fibrePolynomial p d v).roots.toFinset,
      (rootMultiplicity a (fibrePolynomial p d v):K))=(p.natDegree:K) := by
  have h := actualFibreTrace_eq_sum p d (1:K[X]) v
  simp only [actualFibreTrace,eval_one,Multiset.map_const',Multiset.sum_replicate,
    nsmul_eq_mul,mul_one,IsAlgClosed.card_roots_eq_natDegree,
    fibrePolynomial_degree p d hp] at h
  exact h.symm

theorem actualEulerSquareTrace [IsAlgClosed K] [DecidableEq K]
    (F : RatFunc K) (c : K)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hmode : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree) :
    ∃ T : K[X], T.natDegree≤1 ∧ ∀ v,
      (∑ a∈(F.num-C v*F.denom).roots.toFinset,
        (rootMultiplicity a (F.num-C v*F.denom):K)*(c*endpointEulerAt F a)^2) =
      (F.num.natDegree:K)*(c*((F.num.natDegree-F.denom.natDegree:ℕ):K))^2*v^2 +
        T.eval v := by
  obtain ⟨T,hT,hEval⟩ := actualEulerSquareTrace_affineError F c hroots hF hmode
  refine ⟨T,hT,?_⟩
  intro v
  have hh := hEval v
  have hp : F.num-C v*F.denom=fibrePolynomial F.num F.denom.natDegree v := by
    unfold fibrePolynomial
    conv_lhs => rw [ratFunc_denom_eq_X_pow F hroots]
  have hc :
      (∑ a∈(F.num-C v*F.denom).roots.toFinset,
        (rootMultiplicity a (F.num-C v*F.denom):K))=(F.num.natDegree:K) := by
    rw [hp]
    exact fibreMultiplicity_sum F.num F.denom.natDegree hF v
  simp_rw [mul_sub] at hh
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hc] at hh
  linear_combination -hh

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.squareCorrection_degree
#print axioms Conjectures.Erdos.P931.UpperEndpoint.squareCorrection_constant
#print axioms Conjectures.Erdos.P931.UpperEndpoint.correctionTrace_affine
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualEulerSquareTrace_affineError
#print axioms Conjectures.Erdos.P931.UpperEndpoint.fibreMultiplicity_sum
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualEulerSquareTrace
