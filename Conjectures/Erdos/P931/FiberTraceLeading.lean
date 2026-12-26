module
public import Conjectures.Erdos.P931.LowerEndpointReciprocal

/-! The highest weighted coefficient of actual Newton traces. For a pole
of order m, the trace of t^(mr) has top coefficient m/lc(p)^r.
This identifies actual trace coefficients, not only a degree bound. -/
@[expose] public section
namespace Conjectures.Erdos.P931.FiberNewtonTrace
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

def tracePoly (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (n : ℕ) : K[X] :=
  (fibrePowerTrace p d n hp).choose

theorem tracePoly_degree (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (n : ℕ) :
    (p.natDegree-d)*(tracePoly p d hp n).natDegree≤n :=
  (fibrePowerTrace p d n hp).choose_spec.1

theorem tracePoly_eval (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (n : ℕ) (v : K) :
    (tracePoly p d hp n).eval v = powerSum (fibrePolynomial p d v).roots n :=
  (fibrePowerTrace p d n hp).choose_spec.2 v

def signedElementary (p : K[X]) (d n : ℕ) : K[X] :=
  C ((-1:K)^n) * fibreElementary p d n

omit [IsAlgClosed K] in
theorem signedElementary_eq (p : K[X]) (d n : ℕ) (hp : d<p.natDegree) :
    signedElementary p d n =
      if n≤p.natDegree then C (p.leadingCoeff⁻¹) *
        (C (p.coeff (p.natDegree-n)) -
          (if n=p.natDegree-d then X else 0)) else 0 := by
  have hsign : (-1:K)^n * (-1)^n=1 := by rw [← mul_pow]; simp
  unfold signedElementary fibreElementary
  by_cases hn : n≤p.natDegree
  · rw [ite_eq_left hn,ite_eq_left hn,← mul_assoc,← map_mul,← mul_div_assoc,hsign,one_div]
    have he : (p.natDegree-n=d) = (n=p.natDegree-d) := by
      apply propext
      omega
    simp only [he]
  · rw [ite_eq_right hn,ite_eq_right hn,mul_zero]

omit [IsAlgClosed K] in
theorem signedElementary_off (p : K[X]) (d n : ℕ) (hp : d<p.natDegree)
    (hn : n≠p.natDegree-d) :
    ∃ c : K, signedElementary p d n = C c := by
  rw [signedElementary_eq p d n hp]
  by_cases h : n≤p.natDegree
  · rw [ite_eq_left h,ite_eq_right hn,sub_zero,← map_mul]
    exact ⟨_,rfl⟩
  · exact ⟨0,by rw [ite_eq_right h,map_zero]⟩

omit [IsAlgClosed K] in
theorem signedElementary_main (p : K[X]) (d : ℕ) (hp : d<p.natDegree) :
    signedElementary p d (p.natDegree-d) =
      C (p.leadingCoeff⁻¹*p.coeff d) - C (p.leadingCoeff⁻¹)*X := by
  rw [signedElementary_eq p d _ hp,ite_eq_left (Nat.sub_le _ _),ite_eq_left rfl,
    mul_sub,← map_mul,show p.natDegree-(p.natDegree-d)=d by omega]


theorem tracePoly_newton (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (n : ℕ) (hn : 0<n) :
    tracePoly p d hp n =
      -(C (n:K)*signedElementary p d n) -
        ∑ a∈(Finset.antidiagonal n).filter (fun a => a.1 ∈ Set.Ioo 0 n),
          signedElementary p d a.1*tracePoly p d hp a.2 := by
  apply Polynomial.funext
  intro v
  rw [tracePoly_eval]
  simp only [eval_sub,eval_neg,eval_mul,eval_C,eval_finsetSum,
    signedElementary,fibreElementary_eval _ _ _ hp,tracePoly_eval]
  rw [multisetNewton _ _ hn,pow_succ]
  congr 1
  ring

theorem tracePoly_degree_lt (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (n r : ℕ) (h : n<(p.natDegree-d)*r) :
    (tracePoly p d hp n).natDegree<r := by
  have hh := tracePoly_degree p d hp n
  by_contra! h'
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ h').trans hh)) h

theorem tracePoly_weighted_coeff (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (r : ℕ) (hr : 0<r) :
    (tracePoly p d hp ((p.natDegree-d)*r)).coeff r =
      ((p.natDegree-d:ℕ):K)*p.leadingCoeff⁻¹^r := by
  classical
  let m := p.natDegree-d
  have hm : 0<m := by dsimp [m]; omega
  change (tracePoly p d hp (m*r)).coeff r = (m:K)*p.leadingCoeff⁻¹^r
  induction r with
  | zero => omega
  | succ r ih =>
    let n := m*(r+1)
    let A := (Finset.antidiagonal n).filter (fun a => a.1 ∈ Set.Ioo 0 n)
    have hn : 0<n := Nat.mul_pos hm (by omega)
    have hA (a : ℕ×ℕ) (ha : a∈A) : a.1+a.2=n ∧ 0<a.1 ∧ a.1<n := by
      exact ⟨Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1,
        (Finset.mem_filter.mp ha).2.1,(Finset.mem_filter.mp ha).2.2⟩
    have hzero (a : ℕ×ℕ) (ha : a∈A) (hne : a.1≠m) :
        (signedElementary p d a.1*tracePoly p d hp a.2).coeff (r+1)=0 := by
      obtain ⟨c,hc⟩ := signedElementary_off p d a.1 hp hne
      rw [hc,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
        (tracePoly_degree_lt p d hp a.2 (r+1) (by
          change a.2<n
          have h := hA a ha
          omega)),mul_zero]
    change (tracePoly p d hp n).coeff (r+1) = _
    rw [tracePoly_newton p d hp n hn,coeff_sub,coeff_neg,coeff_C_mul,finsetSum_coeff]
    by_cases hr0 : r=0
    · subst r
      have he : n=m := by simp [n]
      have hsum : ∑ a∈A, (signedElementary p d a.1*tracePoly p d hp a.2).coeff 1=0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply hzero a ha
        have h := hA a ha
        omega
      rw [hsum,sub_zero,he,show m=p.natDegree-d by rfl,signedElementary_main p d hp]
      simp
    · have hrpos : 0<r := Nat.pos_of_ne_zero hr0
      have hmn : m<n := by
        dsimp [n]
        nlinarith
      obtain ⟨c,hc⟩ := signedElementary_off p d n hp (by change n≠m; omega)
      rw [hc,coeff_C,ite_eq_right (by omega),mul_zero,neg_zero]
      have hmem : (m,m*r)∈A := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_antidiagonal.mpr (by dsimp [n]; ring),
          hm,hmn⟩
      rw [Finset.sum_eq_single_of_mem (m,m*r) hmem]
      · rw [zero_sub,show m=p.natDegree-d by rfl, signedElementary_main p d hp,
          sub_mul,coeff_sub,coeff_C_mul]
        rw [mul_assoc (C p.leadingCoeff⁻¹),coeff_C_mul,coeff_X_mul]
        have hz : (tracePoly p d hp (m*r)).coeff (r+1)=0 :=
          coeff_eq_zero_of_natDegree_lt (tracePoly_degree_lt p d hp _ _ (by
            change m*r<m*(r+1)
            exact Nat.mul_lt_mul_of_pos_left (by omega) hm))
        rw [hz,mul_zero,zero_sub,neg_neg,ih hrpos,pow_succ]
        ring
      · intro a ha hne
        apply hzero a ha
        intro h
        apply hne
        apply Prod.ext
        · exact h
        · have hh := hA a ha
          dsimp [n] at hh
          rw [Nat.mul_succ] at hh
          omega

end
end Conjectures.Erdos.P931.FiberNewtonTrace

#print axioms Conjectures.Erdos.P931.FiberNewtonTrace.tracePoly_weighted_coeff
