module
public import Conjectures.Erdos.P931.UpperEndpointUnequal

/-!
# Signed endpoint residue and the degree capacity of W

The sign comes from the actual label derivative factorials, not from
taking arbitrary square roots of a squared relation. The same
endpoint numerator constant determines the values in all fibres.
For any value w, the number of distinct nonpolar points W=w is at
most the genuine early degree, by the actual Euler numerator.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem endpointLabelFactor_choose_signed {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (n i : ℕ) (hi : i≤n) :
    endpointLabelFactor (consecutiveLabels (K:=K) (n+1)) (i:K)*
      (Nat.choose n i:K)=(-1:K)^(n-i)*(n.factorial:K) := by
  have h := endpointLabelFactor_consecutive (K:=K) i (n-i)
  rw [Nat.add_sub_of_le hi] at h
  have hc : (Nat.choose n i:K)*(i.factorial:K)*((n-i).factorial:K) =
      (n.factorial:K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [h]
  calc
    _ = (-1:K)^(n-i)*((Nat.choose n i:K)*(i.factorial:K)*((n-i).factorial:K)) := by ring
    _ = _ := by rw [hc]

theorem endpointResidue_normalized_signed {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (L n j i : ℕ) (hj : j≤L) (hi : i≤n)
    (c m u : K) (hm : m≠0)
    (h : endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K) =
      c*m*endpointLabelFactor (consecutiveLabels (n+1)) (i:K)*u) :
    (n.factorial:K)/(L.factorial:K)*c*u =
      (-1:K)^(L-j+n-i)*(Nat.choose n i:K)/(m*(Nat.choose L j:K)) := by
  let A := (L.factorial:K)
  let B := (n.factorial:K)
  let Cj := (Nat.choose L j:K)
  let Bi := (Nat.choose n i:K)
  let H := endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K)
  let J := endpointLabelFactor (consecutiveLabels (K:=K) (n+1)) (i:K)
  let sl := (-1:K)^(L-j)
  let sn := (-1:K)^(n-i)
  have hH : H*Cj=sl*A := endpointLabelFactor_choose_signed L j hj
  have hJ : J*Bi=sn*B := endpointLabelFactor_choose_signed n i hi
  have hA : A≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hC : Cj≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
  have hsn : sn*sn=1 := by
    unfold sn
    rw [← mul_pow]
    simp
  change H=c*m*J*u at h
  have hprod : sl*A*Bi=c*m*u*Cj*sn*B := by
    calc
      _ = (H*Cj)*Bi := by rw [hH]
      _ = (c*m*u*Cj)*(J*Bi) := by rw [h]; ring
      _ = _ := by rw [hJ]; ring
  have hh : B*c*u*(m*Cj)=A*(sl*sn)*Bi := by
    calc
      _ = (sn*sn)*(B*c*u*(m*Cj)) := by rw [hsn,one_mul]
      _ = sn*(c*m*u*Cj*sn*B) := by ring
      _ = sn*(sl*A*Bi) := by rw [← hprod]
      _ = _ := by ring
  change B/A*c*u=(-1:K)^(L-j+n-i)*Bi/(m*Cj)
  rw [show L-j+n-i=L-j+(n-i) by omega,pow_add]
  change B/A*c*u=sl*sn*Bi/(m*Cj)
  field_simp [hA,hm,hC]
  linear_combination hh

local notation "ι" => (algebraMap ℂ[X] (RatFunc ℂ))

/-- The actual upper endpoint rational identity fixes the signed
normalized value at every shared nonzero marked root. No arbitrary
choice of sign and no extra local derivative hypothesis occurs. -/
theorem actualUpperSignedResidue_fromIdentity
    (F G : RatFunc ℂ) (n r : ℕ) (c : ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hend : (r+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree)
    (hID : endpointRFProduct G (consecutiveLabels (K:=ℂ) (r+1))=
      ι (C c)*endpointRFProduct F (consecutiveLabels (K:=ℂ) (n+1))*endpointRFEuler G)
    (i j : ℕ) (hi : i≤n) (hj : j≤r) (a : ℂ) (hne : a≠0)
    (ha : a∈markedFibre F i) (hb : a∈markedFibre G j) :
    endpointNormalizedW r (n+1) c F a =
      (-1:ℂ)^(r-j+n-i)*(Nat.choose n i:ℂ)/
        ((markedMultiplicity G j a:ℂ)*(Nat.choose r j:ℂ)) := by
  let S := consecutiveLabels (K:=ℂ) (r+1)
  let T := consecutiveLabels (K:=ℂ) (n+1)
  let d := G.denom.natDegree
  let e := F.denom.natDegree
  have hmode' : (d=0 ∧ e=0) ∨ (G.num.natDegree=2*d ∧ F.num.natDegree=2*e) :=
    hmode.elim (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩)
  have hend' : S.card*G.num.natDegree=T.card*F.num.natDegree+G.num.natDegree := by
    simpa only [S,T,consecutiveLabels_card] using hend
  have hnum := endpointNumerator_of_ratFunc_identity G F S T c hGroots hFroots hmode' hend' hID
  have hden := endpointDenominator_exponent G.num.natDegree F.num.natDegree
    d e S.card T.card hmode' hend'
  have hd : G.denom=X^d := ratFunc_denom_eq_X_pow G hGroots
  have he : F.denom=X^e := ratFunc_denom_eq_X_pow F hFroots
  have hj' : (j:ℂ)∈S := consecutiveLabels_mem_cast j (r+1) (by omega)
  have hi' : (i:ℂ)∈T := consecutiveLabels_mem_cast i (n+1) (by omega)
  have hra : a∈(fibrePolynomial G.num d (j:ℂ)).roots := by
    have h := Multiset.mem_toFinset.mp hb
    change a∈(G.num-C (j:ℂ)*G.denom).roots at h
    rwa [hd,← fibrePolynomial] at h
  have hrb : a∈(fibrePolynomial F.num e (i:ℂ)).roots := by
    have h := Multiset.mem_toFinset.mp ha
    change a∈(F.num-C (i:ℂ)*F.denom).roots at h
    rwa [he,← fibrePolynomial] at h
  have hres := endpointLocalLabelComparison G.num F.num d e hG hF S T
    (j:ℂ) (i:ℂ) a c hj' hi' hra hrb (pow_ne_zero _ hne) hden hnum
  have hm : (rootMultiplicity a (fibrePolynomial G.num d (j:ℂ)):ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      ((rootMultiplicity_pos (fibrePolynomial_nonzero G.num d hG _)).mpr
        ((mem_roots (fibrePolynomial_nonzero G.num d hG _)).mp hra)))
  have hs := endpointResidue_normalized_signed r n j i hj hi c _ _ hm hres
  simpa only [endpointNormalizedW,Nat.add_sub_cancel,endpointEulerAt,markedMultiplicity,hd,
    fibrePolynomial] using hs

/-- Counting W=w among a finite set of nonpolar points comes
from the genuine Euler numerator, not a separate degree bound on
a formally introduced W. -/
theorem upperW_value_count
    (F : RatFunc ℂ) (n r : ℕ) (c w : ℂ) (hc : c≠0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (U : Finset ℂ) (hne : ∀ a∈U,a^F.denom.natDegree≠0)
    (hW : ∀ a∈U,endpointNormalizedW r (n+1) c F a=w) :
    U.card≤F.num.natDegree := by
  let d := F.denom.natDegree
  let k : ℂ := (n.factorial:ℂ)/(r.factorial:ℂ)*c
  have hk : k≠0 := mul_ne_zero (div_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))) hc
  let P := C k*endpointEuler F.num d-C w*X^d
  have hP : P.natDegree=F.num.natDegree := by
    have h₁ : (C k*endpointEuler F.num d).natDegree=F.num.natDegree := by
      rw [natDegree_C_mul_of_isUnit (IsUnit.mk0 k hk),endpointEuler_degree F.num d hF]
    have h₂ : (C w*X^d:ℂ[X]).natDegree<(C k*endpointEuler F.num d).natDegree :=
      (natDegree_C_mul_X_pow_le w d).trans_lt (by rwa [h₁])
    exact (natDegree_sub_eq_left_of_natDegree_lt h₂).trans h₁
  have hP0 : P≠0 := by
    intro hp
    rw [hp,natDegree_zero] at hP
    omega
  have hsub : U⊆P.roots.toFinset := by
    intro a ha
    have hh := hW a ha
    have hh' : k*((endpointEuler F.num d).eval a/a^d)=w := by
      simpa only [endpointNormalizedW,Nat.add_sub_cancel,endpointEulerAt,k,d] using hh
    rw [← mul_div_assoc] at hh'
    have hval : k*(endpointEuler F.num d).eval a=w*a^d :=
      (div_eq_iff (show a^d≠0 from hne a ha)).mp hh'
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hP0).mpr
    change P.eval a=0
    simp only [P,eval_sub,eval_mul,eval_C,eval_pow,eval_X,hval,sub_self]
  calc
    U.card≤P.roots.toFinset.card := Finset.card_le_card hsub
    _≤P.roots.card := Multiset.toFinset_card_le P.roots
    _=F.num.natDegree := by rw [IsAlgClosed.card_roots_eq_natDegree,hP]

/-- The true first-power Euler trace is affine. This supplies the linear
part of the signed triple endpoint test 2W²−W. -/
theorem actualEulerLinearTraceReal
    (F : RatFunc ℂ) (c : ℂ)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hmode : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree) :
    ∃ B C₀ : ℝ, ∀ v : ℝ,
      (∑ a∈(F.num-C (v:ℂ)*F.denom).roots.toFinset,
        (rootMultiplicity a (F.num-C (v:ℂ)*F.denom):ℂ)*
          (c*endpointEulerAt F a)).re=B*v+C₀ := by
  let P := C c*endpointEuler F.num F.denom.natDegree
  have hP : P.natDegree≤1*F.num.natDegree := by
    rw [one_mul]
    exact (natDegree_C_mul_le _ _).trans_eq (endpointEuler_degree F.num F.denom.natDegree hF)
  have hm : (F.denom.natDegree=0 ∧ F.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    hmode.elim (fun h => Or.inl ⟨h,h⟩) (fun h => Or.inr ⟨h,h⟩)
  obtain ⟨T,hT,hEval⟩ := normalizedFractionTrace_degree F F P 1 hroots hF hF hm hP
  have ht : T.natDegree≤1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left F.num.natDegree (show 2≤T.natDegree by omega)
    rw [one_mul] at hT
    rw [Nat.mul_comm F.num.natDegree 2] at hh
    omega
  have hEval' (v : ℂ) : T.eval v=
      ∑ a∈(F.num-C v*F.denom).roots.toFinset,
        (rootMultiplicity a (F.num-C v*F.denom):ℂ)*(c*endpointEulerAt F a) := by
    rw [hEval]
    apply Finset.sum_congr rfl
    intro a _
    simp only [P,eval_mul,eval_C,one_mul,endpointEulerAt,mul_div_assoc]
  refine ⟨(T.coeff 1).re,(T.coeff 0).re,?_⟩
  intro v
  have hh := congrArg Complex.re (hEval' (v:ℂ))
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one ht
  have hTreal : (T.eval (v:ℂ)).re=(T.coeff 1).re*v+(T.coeff 0).re := by
    conv_lhs => rw [hp]
    simp only [eval_add,eval_mul,eval_C,eval_X,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hTreal] at hh
  exact hh.symm

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.endpointLabelFactor_choose_signed
#print axioms Conjectures.Erdos.P931.UpperEndpoint.endpointResidue_normalized_signed
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualUpperSignedResidue_fromIdentity
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperW_value_count
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualEulerLinearTraceReal
