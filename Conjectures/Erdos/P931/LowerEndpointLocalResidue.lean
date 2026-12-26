module
public import Conjectures.Erdos.P931.LowerEndpointReverseTrace
public import Conjectures.Erdos.P931.LowerEndpointResidue

/-!
# Actual marked-point local comparison for normalized rational maps

This transports the endpoint numerator identity to the local residue
formula on either normalized pole pattern. The input is the genuine
root of each reduced fibre polynomial; the multiplicity is
rootMultiplicity of that polynomial. Factoring the early fibre,
cancelling its vanishing power, evaluating at the parameter, and
cancelling the common denominator powers prove the comparison.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Product of the differences between the marked label and the
other labels; this is the derivative of the monic label polynomial
at that label. -/
def endpointLabelFactor [DecidableEq K] (S : Finset K) (j : K) : K :=
  ∏ i ∈ S.erase j, (j-i)

theorem endpointErasedProduct_eval [DecidableEq K] (p : K[X])
    (d : ℕ) (hp : d<p.natDegree) (S : Finset K) (j a : K)
    (hj : j∈S) (ha : a∈(fibrePolynomial p d j).roots) :
    (endpointMarkProduct p d (S.erase j)).eval a =
      a^(d*(S.card-1))*endpointLabelFactor S j := by
  have hroot := (mem_roots (fibrePolynomial_nonzero p d hp j)).mp ha
  have hval : p.eval a=j*a^d := by
    simpa only [Polynomial.IsRoot,fibrePolynomial,eval_sub,eval_mul,eval_C,
      eval_pow,eval_X,sub_eq_zero] using hroot
  unfold endpointMarkProduct endpointLabelFactor
  rw [eval_prod]
  simp only [fibrePolynomial,eval_sub,eval_mul,eval_C,eval_pow,eval_X,hval]
  simp_rw [← sub_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem hj,
    ← pow_mul,mul_comm]

/-- Cancelling the local vanishing power in the exact numerator
identity gives a comparison of the products with their marked
factors removed. Unlike a polynomial-only chain rule argument,
this permits Laurent numerators p/X^d and q/X^e. -/
theorem endpointNumerator_local [CharZero K] [DecidableEq K]
    (p q : K[X]) (d e : ℕ) (hp : d<p.natDegree) (hq : e<q.natDegree)
    (S T : Finset K) (j i a c : K) (hj : j∈S) (hi : i∈T)
    (ha : a∈(fibrePolynomial p d j).roots)
    (hb : a∈(fibrePolynomial q e i).roots)
    (hID : endpointMarkProduct p d S =
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    (endpointMarkProduct p d (S.erase j)).eval a =
      c*(rootMultiplicity a (fibrePolynomial p d j):K)*
        (endpointMarkProduct q e (T.erase i)).eval a*
        (endpointEuler q e).eval a := by
  classical
  let f := fibrePolynomial p d j
  let g := fibrePolynomial q e i
  let A := endpointMarkProduct p d (S.erase j)
  let B := endpointMarkProduct q e (T.erase i)
  let Z : K[X] := X-C a
  let m := rootMultiplicity a f
  have hf0 : f≠0 := fibrePolynomial_nonzero p d hp j
  have hg0 : g≠0 := fibrePolynomial_nonzero q e hq i
  have hfa : f.IsRoot a := (mem_roots hf0).mp ha
  have hga : g.IsRoot a := (mem_roots hg0).mp hb
  have hm : 0<m := (rootMultiplicity_pos hf0).mpr hfa
  obtain ⟨n,hn⟩ : ∃ n : ℕ,m=n+1 := ⟨m-1,by omega⟩
  obtain ⟨U,hU,hUndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 a
  change f=Z^m*U at hU
  rw [hn] at hU
  have hUn : U.eval a≠0 := by
    intro hzero
    exact hUndvd ((dvd_iff_isRoot).mpr hzero)
  obtain ⟨V,hV⟩ := (dvd_iff_isRoot).mpr hga
  change g=Z*V at hV
  have hder : f.derivative =
      Z^n*(C ((n+1:ℕ):K)*U+Z*U.derivative) := by
    rw [hU]
    dsimp only [Z]
    rw [derivative_mul,derivative_pow_succ,derivative_X_sub_C,mul_one,pow_succ]
    push_cast
    ring
  have hEuler : endpointEuler p d =
      Z^n*(X*(C ((n+1:ℕ):K)*U+Z*U.derivative)-C (d:K)*Z*U) := by
    rw [← endpointEuler_fibre p d j,endpointEuler]
    change X*f.derivative-C (d:K)*f=_
    rw [hder,hU,pow_succ]
    ring
  have hFacF : endpointMarkProduct p d S=f*A := by
    unfold endpointMarkProduct
    exact (Finset.mul_prod_erase S (fun i=>fibrePolynomial p d i) hj).symm
  have hFacG : endpointMarkProduct q e T=g*B := by
    unfold endpointMarkProduct
    exact (Finset.mul_prod_erase T (fun i=>fibrePolynomial q e i) hi).symm
  rw [hFacF,hFacG,hU,hV,hEuler] at hID
  have hcancel : Z^(n+1)*(U*A)=
      Z^(n+1)*(C c*(V*B)*
        (X*(C ((n+1:ℕ):K)*U+Z*U.derivative)-C (d:K)*Z*U)) := by
    calc
      _ = C c*(Z*V*B*(Z^n*
          (X*(C ((n+1:ℕ):K)*U+Z*U.derivative)-C (d:K)*Z*U))) := by
        rw [← mul_assoc (Z^(n+1)),hID]
      _ = _ := by rw [pow_succ]; ring
  have hpow : Z^(n+1)≠0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  have hEval := congrArg (Polynomial.eval a) (mul_left_cancel₀ hpow hcancel)
  simp only [eval_mul,eval_sub,eval_add,eval_X,eval_C,Z,sub_self,zero_mul,
    mul_zero,add_zero,sub_zero] at hEval
  have hGder : g.derivative.eval a=V.eval a :=
    derivative_eval_linear_factor g V a hV
  have hGzero : g.eval a=0 := hga
  have hEG : (endpointEuler q e).eval a=a*V.eval a := by
    rw [← endpointEuler_fibre q e i,endpointEuler]
    change (X*g.derivative-C (e:K)*g).eval a=_
    simp only [eval_sub,eval_mul,eval_X,eval_C,hGder,hGzero,mul_zero,sub_zero]
  change A.eval a=c*(m:K)*B.eval a*(endpointEuler q e).eval a
  rw [hn,hEG]
  apply mul_left_cancel₀ hUn
  linear_combination hEval

/-- The denominator degree equality is exactly the power cancellation
needed to compare the label factors with the late Euler derivative. -/
theorem endpointLocalLabelComparison [CharZero K] [DecidableEq K]
    (p q : K[X]) (d e : ℕ) (hp : d<p.natDegree) (hq : e<q.natDegree)
    (S T : Finset K) (j i a c : K) (hj : j∈S) (hi : i∈T)
    (ha : a∈(fibrePolynomial p d j).roots)
    (hb : a∈(fibrePolynomial q e i).roots)
    (hae : a^e≠0) (hden : d*S.card=e*T.card+d)
    (hID : endpointMarkProduct p d S =
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    endpointLabelFactor S j =
      c*(rootMultiplicity a (fibrePolynomial p d j):K)*
        endpointLabelFactor T i*((endpointEuler q e).eval a/a^e) := by
  have hSpos : 0<S.card := Finset.card_pos.mpr ⟨j,hj⟩
  have hTpos : 0<T.card := Finset.card_pos.mpr ⟨i,hi⟩
  have hdS : d*S.card=d*(S.card-1)+d := by
    conv_lhs => rw [show S.card=S.card-1+1 by omega,Nat.mul_add,Nat.mul_one]
  have heT : e*T.card=e*(T.card-1)+e := by
    conv_lhs => rw [show T.card=T.card-1+1 by omega,Nat.mul_add,Nat.mul_one]
  have hd' : d*(S.card-1)=e*(T.card-1)+e := by omega
  have hres := endpointNumerator_local p q d e hp hq S T j i a c hj hi ha hb hID
  rw [endpointErasedProduct_eval p d hp S j a hj ha,
    endpointErasedProduct_eval q e hq T i a hi hb,hd',pow_add] at hres
  have hpow : a^(e*(T.card-1))≠0 := by
    rw [pow_mul]
    exact pow_ne_zero _ hae
  have hres' : a^e*endpointLabelFactor S j =
      c*(rootMultiplicity a (fibrePolynomial p d j):K)*
        endpointLabelFactor T i*(endpointEuler q e).eval a := by
    apply mul_left_cancel₀ hpow
    linear_combination hres
  apply mul_left_cancel₀ hae
  rw [hres']
  field_simp [hae]

local notation "ι" => (algebraMap K[X] (RatFunc K))

/-- One and the same constant c gives the actual rational endpoint
identity and the local formula at every shared marked point.
No derivative values or residue equations are assumed. The inputs
are the original normalized root-sharing and degree-equality
hypotheses of actualRatFunc_endpoint_identity. -/
theorem actualRatFunc_endpoint_residue [IsAlgClosed K] [CharZero K] [DecidableEq K]
    (F G : RatFunc K) (S T : Finset K)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ i∈S, a∈(F.num-C i*F.denom).roots) →
      ∃ j∈T, a∈(G.num-C j*G.denom).roots)
    (hend : S.card*F.num.natDegree=T.card*G.num.natDegree+F.num.natDegree) :
    ∃ c : K, c≠0 ∧
      endpointRFProduct F S=ι (C c)*endpointRFProduct G T*endpointRFEuler F ∧
      ∀ j∈S, ∀ i∈T, ∀ a,
        a∈(F.num-C j*F.denom).roots →
        a∈(G.num-C i*G.denom).roots →
        endpointLabelFactor S j =
          c*(rootMultiplicity a (F.num-C j*F.denom):K)*
            endpointLabelFactor T i*endpointEulerAt G a := by
  classical
  let d := F.denom.natDegree
  let e := G.denom.natDegree
  have hdenF : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
  have hdenG : G.denom=X^e := ratFunc_denom_eq_X_pow G hGroots
  obtain ⟨c,hc,hID⟩ := actualRatFunc_endpoint_identity F G S T hFroots hGroots
    hF hG hmode hshare hend
  have hden := endpointDenominator_exponent F.num.natDegree G.num.natDegree
    d e S.card T.card hmode hend
  -- Recover the cleared numerator equation from the already-proved rational identity.
  have hnum : endpointMarkProduct F.num d S =
      C c*(endpointMarkProduct G.num e T*endpointEuler F.num d) := by
    have hfrac := hID
    rw [endpointRFProduct_fraction F hFroots S,endpointRFProduct_fraction G hGroots T,
      endpointRFEuler_fraction F hFroots] at hfrac
    change ι (endpointMarkProduct F.num d S)/ι ((X:K[X])^(d*S.card)) =
      ι (C c)*(ι (endpointMarkProduct G.num e T)/ι ((X:K[X])^(e*T.card)))*
        (ι (endpointEuler F.num d)/ι ((X:K[X])^d)) at hfrac
    apply RatFunc.algebraMap_injective K
    have hn : ι ((X:K[X])^(d*S.card))≠0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (pow_ne_zero _ X_ne_zero)
    apply (div_left_inj₀ hn).mp
    simp only [hden,pow_add,map_mul] at hfrac ⊢
    rw [mul_assoc (ι (C c)),div_mul_div_comm,← mul_div_assoc] at hfrac
    exact hfrac
  refine ⟨c,hc,hID,?_⟩
  intro j hj i hi a ha hb
  rw [hdenF,← fibrePolynomial] at ha
  rw [hdenG,← fibrePolynomial] at hb
  have hae : a^e≠0 := by
    by_cases he : e=0
    · simp [he]
    · exact pow_ne_zero _ (fibre_root_nonzero G.num e
        (ratFunc_num_constant_ne_zero G hGroots (Nat.pos_of_ne_zero he))
        (Nat.pos_of_ne_zero he) i a hb)
  have hh := endpointLocalLabelComparison F.num G.num d e hF hG S T j i a c
    hj hi ha hb hae hden hnum
  rwa [hdenF,← fibrePolynomial,endpointEulerAt] 

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointErasedProduct_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNumerator_local
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLocalLabelComparison
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_endpoint_residue
