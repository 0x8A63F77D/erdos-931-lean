module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleLogDerivative

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- The actual normalized local degree of a polynomial at a finite point. -/
@[expose] def comparableMultiplicity (F : K[X]) (a : K) : ℕ :=
  rootMultiplicity a (F-C (F.eval a))

omit [CharZero K] in
/-- The local logarithmic-residue identity after clearing all distinct
marked source factors. The polynomial denominator is canceled by an
explicit local factorization, never by evaluating an undefined ratio. -/
theorem comparable_logDerivative_residue (I S : Finset K) (F Q : K[X])
    (a : K) (ha : a∈S) (hi : F.eval a∈I) (hF : 0<F.natDegree)
    (hQ : comparableMarkPolynomial S*F.derivative=((comparableMarkPolynomial I).comp F)*Q) :
    Q.eval a*(comparableMarkPolynomial I).derivative.eval (F.eval a)=
      (comparableMultiplicity F a:K)*(comparableMarkPolynomial (S.erase a)).eval a := by
  let p := (comparableMarkPolynomial I).comp F
  let N := comparableMarkPolynomial (S.erase a)
  let T := Q*(comparableMarkPolynomial I).derivative.comp F
  let Z : K[X] := X-C a
  have hpd : p.natDegree=I.card*F.natDegree := by
    change ((comparableMarkPolynomial I).comp F).natDegree=_
    rw [natDegree_comp,comparableMarkPolynomial_degree]
  have hp0 : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hpd
    exact (Nat.ne_of_gt (Nat.mul_pos (Finset.card_pos.mpr ⟨F.eval a,hi⟩) hF)) hpd.symm
  have hpRoot : p.IsRoot a := by
    change ((comparableMarkPolynomial I).comp F).eval a=0
    rw [eval_comp,comparableMarkPolynomial_eval_zero_iff]
    exact hi
  have hm : 0<rootMultiplicity a p := (rootMultiplicity_pos hp0).mpr hpRoot
  obtain ⟨n,hn⟩ : ∃ n : ℕ,rootMultiplicity a p=n+1 := ⟨rootMultiplicity a p-1,by omega⟩
  obtain ⟨U,hU,hUn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 a
  change p=Z^(rootMultiplicity a p)*U at hU
  rw [hn] at hU
  have hUn' : U.eval a≠0 := fun h=>hUn ((dvd_iff_isRoot).mpr h)
  have hD : p.derivative=Z^n*(C ((n+1:ℕ):K)*U+Z*U.derivative) := by
    rw [hU]
    dsimp only [Z]
    rw [derivative_mul,derivative_pow_succ,derivative_X_sub_C,mul_one,pow_succ]
    push_cast
    ring
  have hID : comparableMarkPolynomial S*p.derivative=p*T := by
    change comparableMarkPolynomial S*((comparableMarkPolynomial I).comp F).derivative=
      ((comparableMarkPolynomial I).comp F)*(Q*(comparableMarkPolynomial I).derivative.comp F)
    rw [derivative_comp,← mul_assoc,hQ,mul_assoc]
  rw [comparableMarkPolynomial_erase_mul S a ha,hD,hU] at hID
  have hcancel : Z^(n+1)*(N*(C ((n+1:ℕ):K)*U+Z*U.derivative))=
      Z^(n+1)*(U*T) := by
    calc
      _ = (Z*N)*(Z^n*(C ((n+1:ℕ):K)*U+Z*U.derivative)) := by rw [pow_succ]; ring
      _ = (Z^(n+1)*U)*T := hID
      _ = _ := by ring
  have h := congrArg (Polynomial.eval a) (mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero a)) hcancel)
  simp only [eval_mul,eval_add,eval_C,Z,eval_sub,eval_X,sub_self,zero_mul,add_zero] at h
  have hT : T.eval a=Q.eval a*(comparableMarkPolynomial I).derivative.eval (F.eval a) := by
    simp only [T,eval_mul,eval_comp]
  rw [hT] at h
  have he : comparableMultiplicity F a=n+1 := by
    rw [← hn]
    exact (comparableMarkPolynomial_comp_multiplicity I F a hi hF).symm
  rw [he]
  apply mul_left_cancel₀ hUn'
  linear_combination -h

/-- At a marked point the cleared polynomial is nonzero; both the
local degree and the erased source product are nonzero. -/
theorem comparable_logDerivative_ne_zero_at_mark (I S : Finset K) (F Q : K[X])
    (a : K) (ha : a∈S) (hi : F.eval a∈I) (hF : 0<F.natDegree)
    (hQ : comparableMarkPolynomial S*F.derivative=((comparableMarkPolynomial I).comp F)*Q) :
    Q.eval a≠0 := by
  have hp : F-C (F.eval a)≠0 := by
    intro h
    have hd : (F-C (F.eval a)).natDegree=F.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have hm : comparableMultiplicity F a≠0 :=
    ((rootMultiplicity_pos hp).mpr (by simp [IsRoot])).ne'
  have h := comparable_logDerivative_residue I S F Q a ha hi hF hQ
  intro hzero
  rw [hzero,zero_mul] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm)
    (comparableMarkPolynomial_eval_ne_zero _ _ (Finset.notMem_erase _ _)) h.symm

omit [CharZero K] in
/-- If a marked early point is not marked on this map, its cleared
logarithmic polynomial vanishes there. -/
theorem comparable_logDerivative_zero_at_exclusive (I S : Finset K) (F Q : K[X])
    (a : K) (ha : a∈S) (hi : F.eval a∉I)
    (hQ : comparableMarkPolynomial S*F.derivative=((comparableMarkPolynomial I).comp F)*Q) :
    Q.eval a=0 := by
  have h := congrArg (Polynomial.eval a) hQ
  simp only [eval_mul,eval_comp,(comparableMarkPolynomial_eval_zero_iff S a).mpr ha,zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (comparableMarkPolynomial_eval_ne_zero _ _ hi)

omit [CharZero K] in
/-- At a shared mark the two actual cleared polynomials have precisely
the ratio dictated by the local degrees and target-label factors. -/
theorem comparable_logDerivative_shared_ratio (I S : Finset K) (F G QF QG : K[X])
    (a : K) (ha : a∈S) (hi : F.eval a∈I) (hj : G.eval a∈I)
    (hF : 0<F.natDegree) (hG : 0<G.natDegree)
    (hQF : comparableMarkPolynomial S*F.derivative=((comparableMarkPolynomial I).comp F)*QF)
    (hQG : comparableMarkPolynomial S*G.derivative=((comparableMarkPolynomial I).comp G)*QG) :
    QF.eval a * (comparableMultiplicity G a:K) *
      (comparableMarkPolynomial I).derivative.eval (F.eval a) =
      QG.eval a * (comparableMultiplicity F a:K) *
        (comparableMarkPolynomial I).derivative.eval (G.eval a) := by
  have hf := comparable_logDerivative_residue I S F QF a ha hi hF hQF
  have hg := comparable_logDerivative_residue I S G QG a ha hj hG hQG
  linear_combination (comparableMultiplicity G a:K)*hf-(comparableMultiplicity F a:K)*hg

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_logDerivative_residue
#print axioms Conjectures.Erdos.P931.comparable_logDerivative_ne_zero_at_mark
#print axioms Conjectures.Erdos.P931.comparable_logDerivative_zero_at_exclusive
#print axioms Conjectures.Erdos.P931.comparable_logDerivative_shared_ratio
