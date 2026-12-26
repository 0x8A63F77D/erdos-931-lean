module
public import Conjectures.Erdos.P931.LowerEndpointFiberTraces
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Actual reciprocal fibres and Laurent traces

No root ordering is chosen. Over an algebraically closed field, reversal
transports the full root multiset by inversion, with multiplicities, as
long as the constant coefficient is nonzero. For p(t)/t^d with
0<d<M=deg p, its reversed fibre polynomial is reverse(p)(s)-v*s^(M-d).
Combining the two actual Newton traces gives a polynomial trace of
U(t)+V(1/t) of the expected degree.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem reverse_degree_of_constant (p : K[X]) (h0 : p.coeff 0≠0) :
    p.reverse.natDegree=p.natDegree := by
  apply le_antisymm (reverse_natDegree_le p)
  apply le_natDegree_of_ne_zero
  rw [coeff_reverse,revAt_le le_rfl,Nat.sub_self]
  exact h0

/-- Reversal of one genuine nonzero linear root. -/
theorem reverse_linear_roots (a : K) (ha : a≠0) :
    ((X-C a : K[X]).reverse).roots={a⁻¹} := by
  have hr : (X-C a : K[X]).reverse=1-C a*X := by
    rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
  have he : C (-a)*(X-C a⁻¹ : K[X])=1-C a*X := by
    rw [mul_sub,← map_mul,neg_mul,mul_inv_cancel₀ ha]
    simp only [map_neg,map_one]
    ring
  rw [hr,← he,roots_C_mul _ (neg_ne_zero.mpr ha),roots_X_sub_C]

/-- Reverse a product of actual linear factors: no roots are lost or
identified. The hypothesis excludes zero, the point mapped to infinity. -/
theorem reverse_product_roots (s : Multiset K) (hs : 0∉s) :
    ((s.map fun a => X-C a).prod.reverse).roots=s.map Inv.inv := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    change ((1:K[X]).reverse).roots=0
    rw [← C_1,reverse_C,roots_C]
  | cons a s ih =>
    have ha : a≠0 := by
      intro h
      exact hs (by simp [h])
    have hs' : 0∉s := by
      intro hz
      exact hs (Multiset.mem_cons_of_mem hz)
    have hprod : (s.map fun a => X-C a).prod≠(0:K[X]) :=
      (monic_multisetProd_X_sub_C s).ne_zero
    have h1 : ((X-C a : K[X]).reverse)≠0 :=
      fun hz => X_sub_C_ne_zero a (reverse_eq_zero.mp hz)
    have h2 : ((s.map fun a => X-C a).prod.reverse)≠(0:K[X]) :=
      fun hz => hprod (reverse_eq_zero.mp hz)
    simp only [Multiset.map_cons,Multiset.prod_cons]
    rw [reverse_mul_of_domain,roots_mul (mul_ne_zero h1 h2),
      reverse_linear_roots a ha,ih hs']
    simp

/-- The root multiset of reverse(p) is exactly the inverse root multiset
of p. This applies to all multiple roots, not just the separable case. -/
theorem reverse_roots_eq_map_inv [IsAlgClosed K] (p : K[X])
    (h0 : p.coeff 0≠0) :
    p.reverse.roots=p.roots.map Inv.inv := by
  classical
  have hp : p≠0 := by
    intro hz
    exact h0 (by simp [hz])
  have hl : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hp
  have hz : 0∉p.roots := by
    intro h
    have hr := (mem_roots hp).mp h
    exact h0 (zero_isRoot_iff_coeff_zero_eq_zero.mp hr)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (show p.roots.card=p.natDegree from IsAlgClosed.card_roots_eq_natDegree)
  calc
    p.reverse.roots =
        (C p.leadingCoeff*(p.roots.map fun a => X-C a).prod).reverse.roots :=
      congrArg (fun p : K[X] => p.reverse.roots) hfac.symm
    _ = ((p.roots.map fun a => X-C a).prod.reverse).roots := by
      rw [reverse_mul_of_domain,reverse_C,roots_C_mul _ hl]
    _ = _ := reverse_product_roots _ hz

theorem fibrePolynomial_constant (p : K[X]) (d : ℕ) (hd : 0<d) (v : K) :
    (fibrePolynomial p d v).coeff 0=p.coeff 0 := by
  rw [fibrePolynomial,coeff_sub,coeff_C_mul_X_pow,
    ite_eq_right (Nat.ne_of_lt hd),sub_zero]

/-- No finite root is zero in the two-pole model: the zero of the
parameter is a pole. -/
theorem fibre_root_nonzero (p : K[X]) (d : ℕ) (h0 : p.coeff 0≠0) (hd : 0<d)
    (v a : K) (ha : a∈(fibrePolynomial p d v).roots) : a≠0 := by
  have hf : fibrePolynomial p d v≠0 := by
    intro h
    have h' := fibrePolynomial_constant p d hd v
    rw [h,coeff_zero] at h'
    exact h0 h'.symm
  intro h
  subst a
  apply h0
  rw [← fibrePolynomial_constant p d hd v]
  exact zero_isRoot_iff_coeff_zero_eq_zero.mp ((mem_roots hf).mp ha)

/-- The roots used above are the actual finite value-fibre of p(t)/t^d,
not an auxiliary list of formal roots. -/
theorem fibre_root_iff_fraction (p : K[X]) (d : ℕ) (hp : d<p.natDegree)
    (v a : K) (ha : a≠0) :
    a∈(fibrePolynomial p d v).roots ↔ p.eval a/a^d=v := by
  have hf : fibrePolynomial p d v≠0 := by
    intro h
    have h' := fibrePolynomial_degree p d hp v
    rw [h,natDegree_zero] at h'
    omega
  rw [mem_roots hf,Polynomial.IsRoot,fibrePolynomial,eval_sub,eval_mul,
    eval_C,eval_pow,eval_X,sub_eq_zero,div_eq_iff (pow_ne_zero _ ha)]

/-- Multiplying p(1/s)-v/s^d by s^M gives the other ordinary fibre
polynomial. The degree M is fixed, independent of v. -/
theorem fibrePolynomial_reverse (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (v : K) :
    (fibrePolynomial p d v).reverse =
      fibrePolynomial p.reverse (p.natDegree-d) v := by
  rw [reverse,fibrePolynomial_degree p d hp v]
  unfold fibrePolynomial
  rw [reflect_sub,reflect_C_mul_X_pow,revAt_le hp.le]
  rfl

theorem reciprocal_fibre_roots [IsAlgClosed K] (p : K[X]) (d : ℕ)
    (h0 : p.coeff 0≠0) (hd : 0<d) (hp : d<p.natDegree) (v : K) :
    (fibrePolynomial p.reverse (p.natDegree-d) v).roots =
      (fibrePolynomial p d v).roots.map Inv.inv := by
  rw [← fibrePolynomial_reverse p d hp v]
  apply reverse_roots_eq_map_inv
  rwa [fibrePolynomial_constant p d hd v]

def inverseFibreTrace (p : K[X]) (d : ℕ) (V : K[X]) (v : K) : K :=
  ((fibrePolynomial p d v).roots.map fun a => V.eval a⁻¹).sum

/-- A genuine inverse-parameter trace. Note the factor d, the pole order
at zero, rather than M-d, the pole order at infinity. -/
theorem inverseFibreTrace_degree [IsAlgClosed K] (p V : K[X]) (d : ℕ)
    (h0 : p.coeff 0≠0) (hd : 0<d) (hp : d<p.natDegree) :
    ∃ T : K[X], d*T.natDegree≤V.natDegree ∧
      ∀ v, T.eval v=inverseFibreTrace p d V v := by
  have hrev := reverse_degree_of_constant p h0
  have hh : p.natDegree-d<p.reverse.natDegree := by rw [hrev]; omega
  obtain ⟨T,hT,hEval⟩ := actualFibreTrace_degree p.reverse V (p.natDegree-d) hh
  have hsub : p.reverse.natDegree-(p.natDegree-d)=d := by rw [hrev]; omega
  rw [hsub] at hT
  refine ⟨T,hT,?_⟩
  intro v
  rw [hEval,actualFibreTrace,reciprocal_fibre_roots p d h0 hd hp v,inverseFibreTrace,
    Multiset.map_map]
  rfl

/-- A Laurent polynomial presented as U(t)+V(1/t). The representation
is allowed a nonunique constant term; the trace of the value itself is
unambiguous. Every fibre here contains only nonzero finite points. -/
def actualLaurentTrace (p : K[X]) (d : ℕ) (U V : K[X]) (v : K) : K :=
  ((fibrePolynomial p d v).roots.map fun a => U.eval a+V.eval a⁻¹).sum

theorem actualLaurentTrace_eq_sum [DecidableEq K] (p : K[X]) (d : ℕ)
    (U V : K[X]) (v : K) :
    actualLaurentTrace p d U V v =
      ∑ a∈(fibrePolynomial p d v).roots.toFinset,
        (rootMultiplicity a (fibrePolynomial p d v):K)*(U.eval a+V.eval a⁻¹) := by
  classical
  simp only [actualLaurentTrace,Finset.sum_multiset_map_count,count_roots,nsmul_eq_mul]

/-- Both sides of a genuine two-pole parameter contribute to the same
polynomial trace. The quotient bounds are exactly their Newton bounds. -/
theorem actualLaurentTrace_degree [IsAlgClosed K] (p U V : K[X]) (d : ℕ)
    (h0 : p.coeff 0≠0) (hd : 0<d) (hp : d<p.natDegree) :
    ∃ T : K[X], T.natDegree≤max (U.natDegree/(p.natDegree-d)) (V.natDegree/d) ∧
      ∀ v, T.eval v=actualLaurentTrace p d U V v := by
  obtain ⟨Tu,hTu,heu⟩ := actualFibreTrace_degree p U d hp
  obtain ⟨Tv,hTv,hev⟩ := inverseFibreTrace_degree p V d h0 hd hp
  have hu : Tu.natDegree≤U.natDegree/(p.natDegree-d) :=
    (Nat.le_div_iff_mul_le (by omega : 0<p.natDegree-d)).2
      (by simpa only [Nat.mul_comm] using hTu)
  have hv : Tv.natDegree≤V.natDegree/d :=
    (Nat.le_div_iff_mul_le hd).2 (by simpa only [Nat.mul_comm] using hTv)
  refine ⟨Tu+Tv,(natDegree_add_le _ _).trans (max_le_max hu hv),?_⟩
  intro v
  rw [eval_add,heu,hev,actualFibreTrace,inverseFibreTrace,actualLaurentTrace,
    Multiset.sum_map_add]

/-- If two pole ratios agree, either local weighted degree bound gives the
global degree-ratio bound. This is an exact integer identity. -/
theorem proportionalDegreeBound (a b c d k n : ℕ)
    (ha : 0<a) (hcross : b*c=a*d) (h : a*n≤k*c) :
    (a+b)*n≤k*(c+d) := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a*((a+b)*n) = (a+b)*(a*n) := by ring
    _ ≤ (a+b)*(k*c) := Nat.mul_le_mul_left _ h
    _ = k*(a*c+b*c) := by ring
    _ = a*(k*(c+d)) := by rw [hcross]; ring

/-- Degree-ratio form for the two common poles. Here e,f are the bounds
on the pole orders of a second map at infinity and zero. The agreement of
ratios is d*e=(M-d)*f. Any Laurent polynomial with its two pole orders
bounded by k times those orders has a trace of degree at most
k*(e+f)/M, for the very same full fibre. -/
theorem proportionalLaurentTrace_degree [IsAlgClosed K]
    (p U V : K[X]) (d e f k : ℕ)
    (h0 : p.coeff 0≠0) (hd : 0<d) (hp : d<p.natDegree)
    (hcross : d*e=(p.natDegree-d)*f)
    (hU : U.natDegree≤k*e) (hV : V.natDegree≤k*f) :
    ∃ T : K[X], p.natDegree*T.natDegree≤k*(e+f) ∧
      ∀ v, T.eval v=actualLaurentTrace p d U V v := by
  obtain ⟨Tu,hTu,heu⟩ := actualFibreTrace_degree p U d hp
  obtain ⟨Tv,hTv,hev⟩ := inverseFibreTrace_degree p V d h0 hd hp
  have hu := proportionalDegreeBound (p.natDegree-d) d e f k Tu.natDegree
    (by omega) hcross (hTu.trans hU)
  have hv := proportionalDegreeBound d (p.natDegree-d) f e k Tv.natDegree
    hd hcross.symm (hTv.trans hV)
  rw [show p.natDegree-d+d=p.natDegree by omega] at hu
  rw [show d+(p.natDegree-d)=p.natDegree by omega, Nat.add_comm f e] at hv
  refine ⟨Tu+Tv,?_ ,?_⟩
  · apply (Nat.mul_le_mul_left _ (natDegree_add_le Tu Tv)).trans
    rcases le_total Tu.natDegree Tv.natDegree with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  · intro v
    rw [eval_add,heu,hev,actualFibreTrace,inverseFibreTrace,actualLaurentTrace,
      Multiset.sum_map_add]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.reverse_roots_eq_map_inv
#print axioms Conjectures.Erdos.P931.LowerEndpoint.reciprocal_fibre_roots
#print axioms Conjectures.Erdos.P931.LowerEndpoint.inverseFibreTrace_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualLaurentTrace_eq_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualLaurentTrace_degree

#print axioms Conjectures.Erdos.P931.LowerEndpoint.proportionalLaurentTrace_degree

#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibre_root_iff_fraction
