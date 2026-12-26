module
public import Conjectures.Erdos.P931.LowerEndpointBipolarMap
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Global endpoint identity from actual fibre products

The numerator of t F'(t), for F=p(t)/t^d, is t p'(t)-d p(t).
At a nonzero marked root it contains all but one copy of the early
multiplicity; a late marked root supplies that last copy. At zero in
the single-pole case, the factor t itself supplies the last copy.
Divisibility and the exact endpoint degree then force a constant
quotient. This proof uses only actual fibre roots, not an assumed
equality of formal ramification tables.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def endpointEuler (p : K[X]) (d : ℕ) : K[X] :=
  X*p.derivative-C (d:K)*p

theorem endpointEuler_coeff (p : K[X]) (d n : ℕ) :
    (endpointEuler p d).coeff n=((n:K)-(d:K))*p.coeff n := by
  cases n with
  | zero =>
    rw [endpointEuler,coeff_sub,coeff_X_mul_zero,coeff_C_mul]
    simp
  | succ n =>
    rw [endpointEuler,coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast
    ring

theorem fibrePolynomial_nonzero (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (i : K) :
    fibrePolynomial p d i≠0 := by
  intro h
  have hh := fibrePolynomial_degree p d hp i
  rw [h,natDegree_zero] at hh
  omega

section
variable [CharZero K]

theorem endpointEuler_nonzero (p : K[X]) (d : ℕ) (hp : d<p.natDegree) :
    endpointEuler p d≠0 := by
  have hp0 : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hp
    omega
  have hcoef : p.coeff p.natDegree≠0 := leadingCoeff_ne_zero.mpr hp0
  have hd : (p.natDegree:K)-(d:K)≠0 :=
    sub_ne_zero.mpr (fun h => hp.ne' (Nat.cast_injective h))
  have hc : (endpointEuler p d).coeff p.natDegree≠0 := by
    rw [endpointEuler_coeff]
    exact mul_ne_zero hd hcoef
  intro h
  exact hc (by rw [h,coeff_zero])

theorem endpointEuler_degree (p : K[X]) (d : ℕ) (hp : d<p.natDegree) :
    (endpointEuler p d).natDegree=p.natDegree := by
  apply le_antisymm
  · have hX : (X*p.derivative).natDegree≤p.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      have := natDegree_derivative_le p
      omega
    have hc : (C (d:K)*p).natDegree≤p.natDegree := natDegree_C_mul_le _ _
    exact (natDegree_sub_le _ _).trans (max_le_iff.mpr ⟨hX,hc⟩)
  · apply le_natDegree_of_ne_zero
    rw [endpointEuler_coeff]
    have hp0 : p≠0 := by
      intro h
      rw [h,natDegree_zero] at hp
      omega
    exact mul_ne_zero (sub_ne_zero.mpr (fun h => hp.ne' (Nat.cast_injective h)))
      (leadingCoeff_ne_zero.mpr hp0)

/- The Euler numerator does not depend on subtracting the target label. -/
omit [CharZero K] in
theorem endpointEuler_fibre (p : K[X]) (d : ℕ) (i : K) :
    endpointEuler (fibrePolynomial p d i) d=endpointEuler p d := by
  ext n
  rw [endpointEuler_coeff,endpointEuler_coeff,fibrePolynomial,coeff_sub,coeff_C_mul_X_pow]
  by_cases h : n=d
  · subst n
    simp
  · rw [ite_eq_right h,sub_zero]

theorem endpointEuler_mult_lower (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (i a : K) (ha : a∈(fibrePolynomial p d i).roots) :
    rootMultiplicity a (fibrePolynomial p d i)-1≤rootMultiplicity a (endpointEuler p d) := by
  let f := fibrePolynomial p d i
  let n := rootMultiplicity a f-1
  have hf : f≠0 := fibrePolynomial_nonzero p d hp i
  have hR := endpointEuler_nonzero p d hp
  have hfd : (X-C a)^n∣f := (le_rootMultiplicity_iff hf).mp (Nat.sub_le _ _)
  have hdd : (X-C a)^n∣f.derivative := by
    by_cases h : f.derivative=0
    · rw [h]
      exact dvd_zero _
    · apply (le_rootMultiplicity_iff h).mp
      rw [derivative_rootMultiplicity_of_root ((mem_roots hf).mp ha)]
  apply (le_rootMultiplicity_iff hR).mpr
  rw [← endpointEuler_fibre p d i]
  exact dvd_sub (dvd_mul_of_dvd_right hdd _) (dvd_mul_of_dvd_right hfd _)

/-- At zero with a single pole, the extra factor t compensates for the
one derivative loss. -/
theorem endpointEuler_zero_mult (p : K[X]) (hp : 0<p.natDegree) (i : K)
    (ha : (0:K)∈(fibrePolynomial p 0 i).roots) :
    rootMultiplicity 0 (endpointEuler p 0)=rootMultiplicity 0 (fibrePolynomial p 0 i) := by
  have hf := fibrePolynomial_nonzero p 0 hp i
  have hR := endpointEuler_nonzero p 0 hp
  have he : endpointEuler p 0 = X*(fibrePolynomial p 0 i).derivative := by
    rw [← endpointEuler_fibre p 0 i,endpointEuler]
    simp
  have hd : (fibrePolynomial p 0 i).derivative≠0 := by
    intro h
    exact hR (by rw [he,h,mul_zero])
  have hm := (rootMultiplicity_pos hf).mpr ((mem_roots hf).mp ha)
  have hx : rootMultiplicity (0:K) (X:K[X])=1 := by
    simpa only [C_0,sub_zero] using (rootMultiplicity_X_sub_C_self (x:=(0:K)))
  rw [he,rootMultiplicity_mul (mul_ne_zero X_ne_zero hd),hx,
    derivative_rootMultiplicity_of_root ((mem_roots hf).mp ha)]
  omega

end

def endpointMarkProduct (p : K[X]) (d : ℕ) (S : Finset K) : K[X] :=
  ∏ i∈S, fibrePolynomial p d i

theorem endpointMarkProduct_nonzero (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (S : Finset K) :
    endpointMarkProduct p d S≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => fibrePolynomial_nonzero p d hp i)

theorem endpointMarkProduct_degree (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (S : Finset K) :
    (endpointMarkProduct p d S).natDegree=S.card*p.natDegree := by
  rw [endpointMarkProduct,natDegree_prod _ _ (fun i _ => fibrePolynomial_nonzero p d hp i)]
  simp_rw [fibrePolynomial_degree p d hp]
  simp

theorem rootMultiplicity_prod_finite {ι : Type*} (S : Finset ι) (f : ι→K[X])
    (a : K) (h : ∀ i∈S,f i≠0) :
    rootMultiplicity a (∏ i∈S,f i)=∑ i∈S,rootMultiplicity a (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hs : ∀ j∈S,f j≠0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (h i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hs)),ih hs]

/-- Distinct target values cannot describe the same finite root when the
denominator is nonzero there. -/
theorem fibreLabel_unique (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (a i j : K) (ha : a^d≠0)
    (hi : a∈(fibrePolynomial p d i).roots)
    (hj : a∈(fibrePolynomial p d j).roots) : i=j := by
  have hi' := (mem_roots (fibrePolynomial_nonzero p d hp i)).mp hi
  have hj' := (mem_roots (fibrePolynomial_nonzero p d hp j)).mp hj
  have h1 : p.eval a=i*a^d := by
    simpa only [Polynomial.IsRoot,fibrePolynomial,eval_sub,eval_mul,eval_C,eval_pow,eval_X,
      sub_eq_zero] using hi'
  have h2 : p.eval a=j*a^d := by
    simpa only [Polynomial.IsRoot,fibrePolynomial,eval_sub,eval_mul,eval_C,eval_pow,eval_X,
      sub_eq_zero] using hj'
  exact mul_right_cancel₀ ha (h1.symm.trans h2)

/-- Every marked point belongs to exactly one true target fibre; its
multiplicity in the product is the local multiplicity of that fibre. -/
theorem endpointMarkProduct_root (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (h0 : 0<d→p.coeff 0≠0) (S : Finset K) (a : K)
    (ha : a∈(endpointMarkProduct p d S).roots) :
    ∃ i∈S, a∈(fibrePolynomial p d i).roots ∧
      rootMultiplicity a (endpointMarkProduct p d S)=rootMultiplicity a (fibrePolynomial p d i) := by
  classical
  have hP := endpointMarkProduct_nonzero p d hp S
  have has : a∈S.val.bind (fun i => (fibrePolynomial p d i).roots) := by
    have h := roots_prod (fun i => fibrePolynomial p d i) S hP
    exact h ▸ ha
  obtain ⟨i,hi,hri⟩ := Multiset.mem_bind.mp has
  have hiS : i∈S := hi
  have hpow : a^d≠0 := by
    by_cases hd : d=0
    · simp [hd]
    · exact pow_ne_zero _ (fibre_root_nonzero p d (h0 (Nat.pos_of_ne_zero hd))
        (Nat.pos_of_ne_zero hd) i a hri)
  refine ⟨i,hiS,hri,?_⟩
  rw [endpointMarkProduct,rootMultiplicity_prod_finite S _ _ (fun j _=>fibrePolynomial_nonzero p d hp j)]
  apply Finset.sum_eq_single_of_mem i hiS
  intro j hj hji
  by_contra! hh
  have hrj : a∈(fibrePolynomial p d j).roots :=
    (mem_roots (fibrePolynomial_nonzero p d hp j)).mpr
      ((rootMultiplicity_pos (fibrePolynomial_nonzero p d hp j)).mp (Nat.pos_of_ne_zero hh))
  exact hji (fibreLabel_unique p d hp a j i hpow hrj hri)


variable [CharZero K]

/-- The entire numerator divisibility at the lower endpoint. The
single-pole exclusive point is allowed only at zero; for a double pole,
p(0)≠0 already implies zero is not a mark. -/
theorem endpointNumerator_dvd [IsAlgClosed K]
    (p q : K[X]) (d e : ℕ) (hp : d<p.natDegree) (hq : e<q.natDegree)
    (h0 : 0<d→p.coeff 0≠0) (S T : Finset K)
    (hshare : ∀ a, a∈(endpointMarkProduct p d S).roots → a≠0 →
      a∈(endpointMarkProduct q e T).roots) :
    endpointMarkProduct p d S ∣ endpointMarkProduct q e T*endpointEuler p d := by
  classical
  let P := endpointMarkProduct p d S
  let Q := endpointMarkProduct q e T
  let R := endpointEuler p d
  have hP : P≠0 := endpointMarkProduct_nonzero p d hp S
  have hQ : Q≠0 := endpointMarkProduct_nonzero q e hq T
  have hR : R≠0 := endpointEuler_nonzero p d hp
  apply (IsAlgClosed.dvd_iff_roots_le_roots hP (mul_ne_zero hQ hR)).mpr
  apply Multiset.le_iff_count.mpr
  intro a
  rw [count_roots,count_roots,rootMultiplicity_mul (mul_ne_zero hQ hR)]
  by_cases ha : a∈P.roots
  · obtain ⟨i,_,hi,hm⟩ := endpointMarkProduct_root p d hp h0 S a ha
    have hlow := endpointEuler_mult_lower p d hp i a hi
    change rootMultiplicity a P = rootMultiplicity a (fibrePolynomial p d i) at hm
    change rootMultiplicity a (fibrePolynomial p d i)-1≤rootMultiplicity a R at hlow
    by_cases haz : a=0
    · subst a
      have hd : d=0 := by
        by_contra! h
        exact (fibre_root_nonzero p d (h0 (Nat.pos_of_ne_zero h))
          (Nat.pos_of_ne_zero h) i 0 hi) rfl
      subst d
      have hzero := endpointEuler_zero_mult p hp i hi
      change rootMultiplicity 0 R=rootMultiplicity 0 (fibrePolynomial p 0 i) at hzero
      omega
    · have hqpos : 0<rootMultiplicity a Q :=
        (rootMultiplicity_pos hQ).mpr ((mem_roots hQ).mp (hshare a ha haz))
      omega
  · rw [← count_roots,Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-- Global endpoint identity, established from actual roots and the
endpoint degree equality. This theorem expresses the exact nonzero
constant quotient of the two polynomial numerators, in every degree. -/
theorem endpointNumerator_identity [IsAlgClosed K]
    (p q : K[X]) (d e : ℕ) (hp : d<p.natDegree) (hq : e<q.natDegree)
    (h0 : 0<d→p.coeff 0≠0) (S T : Finset K)
    (hshare : ∀ a, a∈(endpointMarkProduct p d S).roots → a≠0 →
      a∈(endpointMarkProduct q e T).roots)
    (hend : S.card*p.natDegree=T.card*q.natDegree+p.natDegree) :
    ∃ c : K, c≠0 ∧ endpointMarkProduct p d S =
      C c*(endpointMarkProduct q e T*endpointEuler p d) := by
  classical
  let P := endpointMarkProduct p d S
  let Q := endpointMarkProduct q e T
  let R := endpointEuler p d
  have hP : P≠0 := endpointMarkProduct_nonzero p d hp S
  have hQ : Q≠0 := endpointMarkProduct_nonzero q e hq T
  have hR : R≠0 := endpointEuler_nonzero p d hp
  obtain ⟨u,hu⟩ := endpointNumerator_dvd p q d e hp hq h0 S T hshare
  change Q*R=P*u at hu
  have hu0 : u≠0 := by
    intro h
    exact (mul_ne_zero hQ hR) (by rw [hu,h,mul_zero])
  have hdeg : P.natDegree=(Q*R).natDegree := by
    rw [natDegree_mul hQ hR]
    change (endpointMarkProduct p d S).natDegree =
      (endpointMarkProduct q e T).natDegree+(endpointEuler p d).natDegree
    rw [endpointMarkProduct_degree p d hp S,endpointMarkProduct_degree q e hq T,endpointEuler_degree p d hp]
    exact hend
  have hd := congrArg natDegree hu
  rw [natDegree_mul hP hu0,← hdeg] at hd
  have hdu : u.natDegree=0 := by omega
  have hcu : u=C (u.coeff 0) := eq_C_of_natDegree_eq_zero hdu
  have hc : u.coeff 0≠0 := fun h => hu0 (by rw [hcu,h,map_zero])
  refine ⟨(u.coeff 0)⁻¹,inv_ne_zero hc,?_⟩
  change P=C ((u.coeff 0)⁻¹)*(Q*R)
  rw [hu,hcu,coeff_C,ite_eq_left rfl]
  have hc' : C ((u.coeff 0)⁻¹)*C (u.coeff 0)=(1:K[X]) := by
    rw [← map_mul,inv_mul_cancel₀ hc,map_one]
  rw [show C ((u.coeff 0)⁻¹)*(P*C (u.coeff 0)) =
    (C ((u.coeff 0)⁻¹)*C (u.coeff 0))*P by ring,hc',one_mul]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEuler_mult_lower
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEuler_zero_mult
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointMarkProduct_root
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNumerator_dvd
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNumerator_identity
