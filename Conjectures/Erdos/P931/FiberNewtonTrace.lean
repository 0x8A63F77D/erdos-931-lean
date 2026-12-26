module
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Multiplicity-weighted traces of actual polynomial fibres

Newton sums produce the trace polynomial itself, without an axiom about
traces of maps.  For a fibre represented by p - v X^d, the coefficient
carrying the fibre value occurs M-d indices below the leading term.
The proofs retain precisely this weighted degree. They apply to all
roots, including multiple roots, over an algebraically closed field.

This source treats polynomial fibres and nonnegative powers of the
parameter. The Laurent / reciprocal case requires a further transport.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.FiberNewtonTrace
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def powerSum (s : Multiset K) (n : ℕ) : K := (s.map fun t => t^n).sum

theorem multisetNewton (s : Multiset K) (n : ℕ) (hn : 0<n) :
    powerSum s n = (-1)^(n+1)*(n:K)*s.esymm n -
      ∑ a ∈ (Finset.antidiagonal n).filter (fun a => a.1 ∈ Set.Ioo 0 n),
        (-1:K)^a.1*s.esymm a.1*powerSum s a.2 := by
  classical
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  let f : Fin l.length → K := l.get
  have hmap : (Finset.univ : Finset (Fin l.length)).val.map f = (l : Multiset K) := by
    rw [Fin.univ_val_map]
    exact congrArg (fun l : List K => (l : Multiset K)) (List.ofFn_get l)
  have hp (j : ℕ) :
      MvPolynomial.aeval (R:=K) f (MvPolynomial.psum (Fin l.length) K j) =
        powerSum (l : Multiset K) j := by
    unfold MvPolynomial.psum powerSum
    simp only [map_sum,map_pow,MvPolynomial.aeval_X]
    rw [Finset.sum_eq_multiset_sum]
    change ((Finset.univ : Finset (Fin l.length)).val.map ((fun t : K => t^j) ∘ f)).sum =
      ((l : Multiset K).map fun t => t^j).sum
    rw [← Multiset.map_map,hmap]
  have he (j : ℕ) :
      MvPolynomial.aeval (R:=K) f (MvPolynomial.esymm (Fin l.length) K j) =
        (l : Multiset K).esymm j := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,hmap]
  have h := congrArg (fun z : MvPolynomial (Fin l.length) K => MvPolynomial.aeval f z)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin l.length) K n hn)
  simp only [map_sub,map_mul,map_pow,map_neg,map_one,map_natCast,map_sum,hp,he] at h
  exact h

/-- Weighted degree can be combined by finite sums, products and differences,
using the ordinary natDegree (zero is harmless). -/
theorem weightedSum_le {ι : Type*} (t : Finset ι) (p : ι → K[X]) (m n : ℕ)
    (hm : 0<m) (h : ∀ i∈t, m*(p i).natDegree≤n) :
    m*(∑ i∈t,p i).natDegree≤n := by
  have h' : ∀ i∈t, (p i).natDegree≤n/m := by
    intro i hi
    exact (Nat.le_div_iff_mul_le hm).2 (by simpa only [Nat.mul_comm] using h i hi)
  have hs := Polynomial.natDegree_sum_le_of_forall_le t p h'
  exact (by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm).1 hs)

theorem weightedMul_le (p q : K[X]) (m i j : ℕ)
    (hp : m*p.natDegree ≤ i) (hq : m*q.natDegree ≤ j) :
    m * (p*q).natDegree ≤ i + j := by
  calc
    _ ≤ m*(p.natDegree + q.natDegree) := Nat.mul_le_mul_left _ natDegree_mul_le
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add hp hq

theorem weightedSub_le (p q : K[X]) (m n : ℕ)
    (hp : m*p.natDegree≤n) (hq : m*q.natDegree≤n) :
    m*(p-q).natDegree≤n := by
  apply (Nat.mul_le_mul_left _ (natDegree_sub_le p q)).trans
  rcases le_total p.natDegree q.natDegree with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- The elementary symmetric functions determine the multiplicity-weighted
power-sum trace, with a degree bound valid for arbitrary exponents. -/
theorem trace_of_elementary (s : K → Multiset K) (E : ℕ → K[X])
    (M m : ℕ) (hm : 0<m) (hcard : ∀ v, (s v).card=M)
    (hE : ∀ n v, (E n).eval v=(s v).esymm n)
    (hd : ∀ n, m*(E n).natDegree≤n) (n : ℕ) :
    ∃ T : K[X], m*T.natDegree≤n ∧ ∀ v, T.eval v=powerSum (s v) n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n=0
    · subst n
      refine ⟨C (M:K),by simp,?_⟩
      intro v
      simp [powerSum,hcard v]
    have hn : 0<n := Nat.pos_of_ne_zero h0
    let P : ℕ → K[X] := fun j => if hj : j<n then (ih j hj).choose else 0
    have hP (j : ℕ) (hj : j<n) : m*(P j).natDegree≤j ∧
        ∀ v, (P j).eval v = powerSum (s v) j := by
      simpa only [P,dite_eq_left hj] using (ih j hj).choose_spec
    let A := (Finset.antidiagonal n).filter (fun a => a.1 ∈ Set.Ioo 0 n)
    let F : ℕ×ℕ → K[X] := fun a => C ((-1:K)^a.1)*E a.1*P a.2
    let H : K[X] := C ((-1:K)^(n+1)*(n:K))*E n
    have hAnt (a : ℕ×ℕ) (ha : a∈A) : a.1+a.2=n ∧ a.2<n := by
      have hs := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have hpos : 0<a.1 := (Finset.mem_filter.mp ha).2.1
      exact ⟨hs,by omega⟩
    refine ⟨H-∑ a∈A,F a,?_ ,?_⟩
    · apply weightedSub_le
      · exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (hd _)
      · apply weightedSum_le _ _ _ _ hm
        intro a ha
        have hd' : m*(C ((-1:K)^a.1)*E a.1).natDegree≤a.1 :=
          (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (hd _)
        have hh := weightedMul_le _ _ _ _ _ hd' (hP a.2 (hAnt a ha).2).1
        exact hh.trans_eq (hAnt a ha).1
    · intro v
      simp only [H,eval_sub,eval_mul,eval_C,eval_finsetSum,hE]
      have hsum :
          (∑ a∈A,(F a).eval v) =
            ∑ a∈A, (-1:K)^a.1*(s v).esymm a.1*powerSum (s v) a.2 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [F,eval_mul,eval_C,hE,(hP a.2 (hAnt a ha).2).2 v]
      rw [hsum]
      exact (multisetNewton (s v) n hn).symm

/-- The actual fibre polynomial of a rational function p/X^d.  Its highest
coefficient does not depend on the value v since d<M. -/
def fibrePolynomial (p : K[X]) (d : ℕ) (v : K) : K[X] :=
  p - C v * X^d

theorem fibrePolynomial_degree (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (v : K) :
    (fibrePolynomial p d v).natDegree=p.natDegree := by
  unfold fibrePolynomial
  exact natDegree_sub_eq_left_of_natDegree_lt
    ((natDegree_C_mul_X_pow_le v d).trans_lt hp)

theorem fibrePolynomial_leading (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (v : K) :
    (fibrePolynomial p d v).leadingCoeff=p.leadingCoeff := by
  change (fibrePolynomial p d v).coeff (fibrePolynomial p d v).natDegree =
    p.coeff p.natDegree
  rw [fibrePolynomial_degree p d hp v, fibrePolynomial, coeff_sub,
    coeff_C_mul_X_pow, ite_eq_right (Nat.ne_of_gt hp), sub_zero]

def fibreElementary (p : K[X]) (d n : ℕ) : K[X] :=
  if n≤p.natDegree then
    C ((-1:K)^n / p.leadingCoeff) *
      (C (p.coeff (p.natDegree-n)) -
       (if p.natDegree-n=d then X else 0))
  else 0

theorem fibreElementary_degree (p : K[X]) (d n : ℕ) (hp : d<p.natDegree) :
    (p.natDegree-d)*(fibreElementary p d n).natDegree≤n := by
  classical
  unfold fibreElementary
  split_ifs with hn hd
  · have hconst : (C (p.coeff (p.natDegree-n))).natDegree≤1 := by
      rw [natDegree_C]
      decide
    have hX : (X:K[X]).natDegree≤1 := natDegree_X_le
    have hd' :
        (C (p.coeff (p.natDegree-n)) - (X:K[X])).natDegree≤1 :=
        natDegree_sub_le_of_le hconst hX
    have hdeg := (natDegree_C_mul_le ((-1:K)^n/p.leadingCoeff) _).trans hd'
    have hmul := Nat.mul_le_mul_left (p.natDegree-d) hdeg
    rw [Nat.mul_one] at hmul
    exact hmul.trans (by omega)
  · rw [sub_zero,← map_mul,natDegree_C,Nat.mul_zero]
    exact Nat.zero_le _
  · rw [natDegree_zero,Nat.mul_zero]
    exact Nat.zero_le _

theorem fibreElementary_eval [IsAlgClosed K] (p : K[X]) (d n : ℕ)
    (hp : d<p.natDegree) (v : K) :
    (fibreElementary p d n).eval v = (fibrePolynomial p d v).roots.esymm n := by
  classical
  have hc : (fibrePolynomial p d v).roots.card=p.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree,fibrePolynomial_degree p d hp]
  by_cases hn : n≤p.natDegree
  · rw [fibreElementary,ite_eq_left hn]
    have hdeg := fibrePolynomial_degree p d hp v
    have hlead := fibrePolynomial_leading p d hp v
    have hcoeff := Polynomial.coeff_eq_esymm_roots_of_card
      (p:=fibrePolynomial p d v) (by rw [hc,hdeg])
      (k:=p.natDegree-n) (by omega)
    rw [hdeg,hlead,show p.natDegree-(p.natDegree-n)=n by omega] at hcoeff
    have hcoeff' : (fibrePolynomial p d v).coeff (p.natDegree-n) =
        p.coeff (p.natDegree-n) - (if p.natDegree-n=d then v else 0) := by
      rw [fibrePolynomial,coeff_sub,coeff_C_mul_X_pow]
    have hE : (C (p.coeff (p.natDegree-n)) -
       (if p.natDegree-n=d then (X:K[X]) else 0)).eval v =
       p.coeff (p.natDegree-n) - (if p.natDegree-n=d then v else 0) := by
      split_ifs <;> simp
    rw [eval_mul,eval_C,hE,← hcoeff',hcoeff]
    have hpn : p≠0 := by
      intro h
      rw [h,natDegree_zero] at hp
      omega
    have hpc : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hpn
    have hsign : (-1:K)^n * (-1)^n=1 := by
      rw [← mul_pow]
      simp
    calc
      _ = ((-1:K)^n*(-1)^n)*(fibrePolynomial p d v).roots.esymm n := by
        field_simp [hpc]
      _ = _ := by rw [hsign,one_mul]
  · rw [fibreElementary,ite_eq_right hn,eval_zero,Multiset.esymm_of_card_lt (by omega : (fibrePolynomial p d v).roots.card<n)]

/-- The true trace of t^n along p(t)/t^d has degree at most n/(M-d). -/
theorem fibrePowerTrace [IsAlgClosed K] (p : K[X]) (d n : ℕ)
    (hp : d<p.natDegree) :
    ∃ T : K[X], (p.natDegree-d)*T.natDegree≤n ∧
      ∀ v, T.eval v=powerSum (fibrePolynomial p d v).roots n := by
  apply trace_of_elementary (fun v => (fibrePolynomial p d v).roots)
    (fibreElementary p d) p.natDegree (p.natDegree-d) (by omega)
  · intro v
    rw [IsAlgClosed.card_roots_eq_natDegree,fibrePolynomial_degree p d hp]
  · exact fun n v => fibreElementary_eval p d n hp v
  · exact fun n => fibreElementary_degree p d n hp

end
end Conjectures.Erdos.P931.FiberNewtonTrace

#print axioms Conjectures.Erdos.P931.FiberNewtonTrace.multisetNewton
#print axioms Conjectures.Erdos.P931.FiberNewtonTrace.trace_of_elementary
#print axioms Conjectures.Erdos.P931.FiberNewtonTrace.fibrePowerTrace
