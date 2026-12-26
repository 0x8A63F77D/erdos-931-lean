module
public import Conjectures.Erdos.P931.IntegerBipolarInterval
public import Conjectures.Erdos.P931.LowerEndpointFiberTraces
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint FiberNewtonTrace
open scoped BigOperators

/-- The second Newton power sum of two full fibres of a real
polynomial of degree >2 is equal. Reuse the actual algebraically
closed trace-degree theorem, after faithful real-to-complex cast. -/
theorem integerBipolar_equal_square_sum
    {n : ℕ} (P : ℝ[X]) (a b : ℝ) (hdeg : 2<P.natDegree)
    (ha : (P-C a).Splits) (hb : (P-C b).Splits)
    (A B : Fin n→ℝ)
    (hAe : Finset.univ.val.map A=(P-C a).roots)
    (hBe : Finset.univ.val.map B=(P-C b).roots) :
    (∑ i,(A i)^2)=∑ i,(B i)^2 := by
  let Q := P.map (algebraMap ℝ ℂ)
  have hQ : Q.natDegree=P.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ) P
  obtain ⟨T,hT,he⟩ := actualFibreTrace_degree Q (X^2) 0 (by rw [hQ]; omega)
  rw [Nat.sub_zero,natDegree_X_pow,hQ] at hT
  have hT0 : T.natDegree=0 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left P.natDegree (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
    nlinarith
  have hTc : T=C (T.coeff 0) := eq_C_of_natDegree_eq_zero hT0
  have hval (u : ℝ) (U : Fin n→ℝ) (hS : (P-C u).Splits)
      (hU : Finset.univ.val.map U=(P-C u).roots) :
      T.eval (u:ℂ)=∑ i,((U i:ℝ):ℂ)^2 := by
    rw [he,actualFibreTrace,fibrePolynomial,pow_zero,mul_one]
    have heq : Q-C (u:ℂ)=(P-C u).map (algebraMap ℝ ℂ) := by simp [Q]
    rw [heq,hS.roots_map,← hU]
    simp only [Multiset.map_map,Function.comp_apply,eval_pow,eval_X]
    rw [Finset.sum_map_val]
    rfl
  have ha' := hval a A ha hAe
  have hb' := hval b B hb hBe
  rw [hTc,eval_C] at ha' hb'
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow]
  exact ha'.symm.trans hb'

/-- Whole-grid motion by a positive step, alternating outwards on
the adjacent pairs of an even-length ordered root multiset,
strictly increases the second moment. -/
theorem integerBipolar_paired_square_growth
    (d : ℕ) (hd : 0<d) (s : ℝ) (hs : 0<s)
    (A B : Fin (2*d)→ℝ) (hA : Monotone A)
    (hmove : ∀ i, (i.val%2=0→B i=A i-s) ∧ (i.val%2=1→B i=A i+s)) :
    (∑ i,(A i)^2)<∑ i,(B i)^2 := by
  let e : Fin d × Fin 2 ≃ Fin (2*d) := finProdFinEquiv.trans (finCongr (Nat.mul_comm d 2))
  have hev (j : Fin d) (r : Fin 2) : (e (j,r)).val=r.val+2*j.val := rfl
  have hsum : 0<∑ i : Fin (2*d),((B i)^2-(A i)^2) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_pos
    · intro j hj
      rw [Fin.sum_univ_two]
      have h0 : (e (j,0)).val%2=0 := by rw [hev]; change (0+2*j.val)%2=0; omega
      have h1 : (e (j,1)).val%2=1 := by rw [hev]; change (1+2*j.val)%2=1; omega
      rw [(hmove _).1 h0,(hmove _).2 h1]
      have hle : e (j,0)≤e (j,1) := by
        change (e (j,0)).val ≤ (e (j,1)).val
        rw [hev,hev]; omega
      have hgap := hA hle
      nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hgap),sq_pos_of_ne_zero hs.ne']
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0,hd⟩⟩
  rwa [Finset.sum_sub_distrib,sub_pos] at hsum

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_equal_square_sum
#print axioms Conjectures.Erdos.P931.integerBipolar_paired_square_growth
