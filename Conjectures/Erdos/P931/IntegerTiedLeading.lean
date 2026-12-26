module
public import Conjectures.Erdos.P931.IntegerClosedDivisor

@[expose] public section

/-!
# Actual tied leading coefficient for the integer-slope kernel

This module retains the real leading coefficient of every highest-weight
column, including negative exponents of the actual leading ratio.  No
non-cancellation assumption is made.  The closed-weight criterion
forces the actual differential to vanish, so the tied Laurent sum must
vanish for every finite-correct coefficient vector.
-/
namespace Conjectures.Erdos.P931.IntegerTiedLeading
open Polynomial GeneralFirstOrder IntegerClosedDivisor
open scoped LaurentSeries BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

def poleScalar (k m : ℕ) (a : K) : K := -(m:K)*a/a^k

def lateExponent (l : ℕ) (c : Col n) : ℤ :=
  (c.v:ℤ)-((l:ℤ)-1)*c.s

def integerWeight (k l d : ℕ) (c : Col n) : ℤ :=
  (c.u:ℤ)+((k:ℤ)-1)*c.s+(d:ℤ)*lateExponent l c

def tiedSum (k l d : ℕ) (W : ℤ) (s : Finset ι) (w : ι→K)
    (c : ι→Col n) (z : K) : K :=
  ∑ i∈s.filter (fun i => integerWeight k l d (c i)=W),
    w i*(d:K)^(c i).s*z^(lateExponent l (c i))

theorem actualWeight (k l m d : ℕ) (c : Col n) :
    weight k l c (m:ℤ) ((d*m:ℕ):ℤ)=(m:ℤ)*integerWeight k l d c := by
  unfold weight integerWeight lateExponent
  push_cast
  ring

/-- The logarithmic differential's actual leading coefficient,
not just its nonvanishing. -/
theorem poleLog_exact [CharZero K] (I : Finset K) {X : LS K} {m : ℕ}
    (hm : 0<m) (hx : jetOrder (-(m:ℤ)) X) (hc : X.coeff (-(m:ℤ))≠0) :
    jetOrder (((I.card:ℤ)-1)*m-1) (localLog I X) ∧
      (localLog I X).coeff (((I.card:ℤ)-1)*m-1) =
        poleScalar I.card m (X.coeff (-(m:ℤ))) := by
  let v (i : K) := X-seriesConstant i
  have h (i : K) (_ : i∈I) :
      jetOrder (-(m:ℤ)) (v i) ∧ (v i).coeff (-(m:ℤ))=X.coeff (-(m:ℤ)) := by
    have e := seriesConstant_order i
    exact ⟨jetOrder_sub hx (lower e (by omega)),by
      simp only [v,HahnSeries.coeff_sub,e (-(m:ℤ)) (by omega),sub_zero]⟩
  obtain ⟨q,r⟩ := prodLeading I v (-(m:ℤ)) (X.coeff (-(m:ℤ))) h
  have qnz : (∏ i∈I,v i).coeff ((I.card:ℤ)*(-(m:ℤ)))≠0 :=
    r.trans_ne (pow_ne_zero _ hc)
  have E := poleEulerLeading q qnz hx hc (by omega : -(m:ℤ)≠0)
  rw [show -(m:ℤ)-1-(I.card:ℤ)*(-(m:ℤ))=((I.card:ℤ)-1)*m-1 by ring,r] at E
  exact ⟨E.1,by simpa only [poleScalar,Int.cast_neg,Int.cast_natCast,localLog,v] using E.2⟩

/-- Leading coefficient of the cleared actual monomial, valid
even when the series leading coefficients themselves are zero. -/
theorem clearedLead_exact (k l : ℕ) (c : Col n) {X Y o p : LS K} {m D : ℤ}
    (hx : jetOrder (-m) X) (hy : jetOrder (-D) Y)
    (ho : jetOrder (((k:ℤ)-1)*m-1) o) (hp : jetOrder (((l:ℤ)-1)*D-1) p) :
    let r := (n:ℤ)*(((k:ℤ)-1)*m-1)-weight k l c m D
    jetOrder r (clearedMono c X Y o p) ∧
      (clearedMono c X Y o p).coeff r =
        (o.coeff (((k:ℤ)-1)*m-1))^(n-c.s) *
        ((X.coeff (-m))^c.u*(Y.coeff (-D))^c.v) *
        (p.coeff (((l:ℤ)-1)*D-1))^c.s := by
  obtain ⟨a,ac⟩ := polePowLeading X hx c.u
  obtain ⟨b,bc⟩ := polePowLeading Y hy c.v
  obtain ⟨f,fc⟩ := polePowLeading o ho (n-c.s)
  obtain ⟨g,gc⟩ := polePowLeading p hp c.s
  have hxy := jetOrder_mul a b
  have qo := jetOrder_mul f hxy
  have h := jetOrder_mul qo g
  have e := coeff_mul_at_bound qo g
  rw [coeff_mul_at_bound f hxy,coeff_mul_at_bound a b,ac,bc,fc,gc] at e
  have q : ((n-c.s:ℕ):ℤ)*(((k:ℤ)-1)*m-1) +
      ((c.u:ℤ)*(-m)+(c.v:ℤ)*(-D)) +(c.s:ℤ)*(((l:ℤ)-1)*D-1)
      = (n:ℤ)*(((k:ℤ)-1)*m-1)-weight k l c m D := by
    rw [Nat.cast_sub c.bound]
    unfold weight
    ring
  rw [q] at h e
  exact ⟨h,e⟩

/-- The exact scalar factor of an integer-weight column:
α and β are actual pole coefficients, z=β/α^d. -/
theorem scalarFactor (k l m d : ℕ) (c : Col n) (a b : K) (ha : a≠0) (hb : b≠0) :
    poleScalar k m a^(n-c.s)*(a^c.u*b^c.v)*poleScalar l (d*m) b^c.s =
      poleScalar k m a^n*a^(integerWeight k l d c) *
        (d:K)^c.s*(b/a^d)^(lateExponent l c) := by
  let O := poleScalar k m a
  let P := poleScalar l (d*m) b
  let E : ℤ := (c.u:ℤ)+((k:ℤ)-1)*c.s
  let h : ℤ := lateExponent l c
  let z := b/a^d
  have hP : P=O*((d:K)*a^((k:ℤ)-1)*b^(1-(l:ℤ))) := by
    dsimp [P,O,poleScalar]
    rw [zpow_sub₀ ha,zpow_sub₀ hb,zpow_natCast,zpow_natCast,zpow_one,zpow_one]
    push_cast
    field_simp [ha,hb]
  have hA : a^c.u*(a^((k:ℤ)-1))^c.s=a^E := by
    rw [← zpow_natCast a c.u,← zpow_natCast (a^((k:ℤ)-1)) c.s,← zpow_mul,← zpow_add₀ ha]
  have hB : b^c.v*(b^(1-(l:ℤ)))^c.s=b^h := by
    rw [← zpow_natCast b c.v,← zpow_natCast (b^(1-(l:ℤ))) c.s,← zpow_mul,← zpow_add₀ hb]
    congr 1
    unfold h lateExponent
    ring
  have hZ : b=a^d*z := by
    dsimp [z]
    field_simp [ha]
  have hBh : b^h=a^((d:ℤ)*h)*z^h := by
    conv_lhs => rw [hZ]
    rw [mul_zpow,← zpow_natCast a d,← zpow_mul]
  have hO : O^(n-c.s)*O^c.s=O^n := by rw [← pow_add,Nat.sub_add_cancel c.bound]
  have hW : E+(d:ℤ)*h=integerWeight k l d c := rfl
  change O^(n-c.s)*(a^c.u*b^c.v)*P^c.s=O^n*a^(integerWeight k l d c)*(d:K)^c.s*z^h
  calc
    _ = (O^(n-c.s)*O^c.s)*(a^c.u*(a^((k:ℤ)-1))^c.s)*
        (b^c.v*(b^(1-(l:ℤ)))^c.s)*(d:K)^c.s := by
      rw [hP]
      simp only [mul_pow]
      ring
    _ = O^n*a^E*b^h*(d:K)^c.s := by rw [hO,hA,hB]
    _ = O^n*(a^E*a^((d:ℤ)*h))*(d:K)^c.s*z^h := by rw [hBh]; ring
    _ = _ := by rw [← zpow_add₀ ha,hW]

private theorem coeffSum (s : Finset ι) (v : ι→LS K) (r : ℤ) :
    (∑ i∈s,v i).coeff r=∑ i∈s,(v i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.coeff_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,HahnSeries.coeff_add,ih]

/-- The exact coefficient of the first possible power of the
actual local expression, summed over every equal-weight column. -/
theorem tiedLocal [CharZero K] (I J : Finset K) {X Y : LS K}
    (m d : ℕ) (hm : 0<m) (hd : 0<d)
    (hx : jetOrder (-(m:ℤ)) X) (hy : jetOrder (-((d*m:ℕ):ℤ)) Y)
    (ha : X.coeff (-(m:ℤ))≠0) (hb : Y.coeff (-((d*m:ℕ):ℤ))≠0)
    (s : Finset ι) (w : ι→K) (c : ι→Col n) (W : ℤ)
    (hw : ∀ i∈s,integerWeight I.card J.card d (c i)≤ W) :
    let a := X.coeff (-(m:ℤ))
    let b := Y.coeff (-((d*m:ℕ):ℤ))
    let r := (n:ℤ)*(((I.card:ℤ)-1)*m-1)-(m:ℤ)*W
    (clearedEval s (fun i=>seriesConstant (w i)) c X Y (localLog I X) (localLog J Y)).coeff r =
      (poleScalar I.card m a^n*a^W)*tiedSum I.card J.card d W s w c (b/a^d) := by
  classical
  dsimp only
  let a := X.coeff (-(m:ℤ))
  let b := Y.coeff (-((d*m:ℕ):ℤ))
  let r := (n:ℤ)*(((I.card:ℤ)-1)*m-1)-(m:ℤ)*W
  let v (i : ι) := clearedMono (c i) X Y (localLog I X) (localLog J Y)
  have hO := poleLog_exact I hm hx ha
  have hP := poleLog_exact J (Nat.mul_pos hd hm) hy hb
  let z := b/a^d
  let C := poleScalar I.card m a^n*a^W
  change (∑ i∈s,seriesConstant (w i)*v i).coeff r =
    C*tiedSum I.card J.card d W s w c z
  rw [coeffSum,tiedSum,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hM := clearedLead_exact I.card J.card (c i) hx hy hO.1 hP.1
  dsimp only at hM
  rw [hO.2,hP.2,actualWeight] at hM
  let U := integerWeight I.card J.card d (c i)
  have hM' : jetOrder ((n:ℤ)*(((I.card:ℤ)-1)*m-1)-(m:ℤ)*U) (v i) ∧
      (v i).coeff ((n:ℤ)*(((I.card:ℤ)-1)*m-1)-(m:ℤ)*U) =
        poleScalar I.card m a^(n-(c i).s)*(a^(c i).u*b^(c i).v)*
          poleScalar J.card (d*m) b^(c i).s := hM
  by_cases he : U=W
  · rw [he] at hM'
    have hR : jetOrder r (v i) := hM'.1
    have hC : (v i).coeff r =
        poleScalar I.card m a^(n-(c i).s)*(a^(c i).u*b^(c i).v)*
          poleScalar J.card (d*m) b^(c i).s := hM'.2
    have e := coeff_mul_at_bound (seriesConstant_order (w i)) hR
    rw [zero_add,seriesConstant_coeff,hC,
      scalarFactor I.card J.card m d (c i) a b ha hb,
      show integerWeight I.card J.card d (c i)=W from he] at e
    rw [ite_eq_left (show integerWeight I.card J.card d (c i)=W from he)]
    exact e.trans (by dsimp [C,z]; ring)
  · have hlt : U<W := lt_of_le_of_ne (hw i hi) he
    have hmp : (0:ℤ)<m := by exact_mod_cast hm
    have hlt' := mul_lt_mul_of_pos_left hlt hmp
    have q := jetOrder_mul (seriesConstant_order (w i)) hM'.1
    rw [zero_add] at q
    rw [ite_eq_right (show integerWeight I.card J.card d (c i)≠W from he)]
    exact q r (by dsimp [r]; linarith)

/-- The tied expression is forced to vanish by the actual global
coefficient identity, with its true leading ratio. -/
theorem tiedLeading_zero [CharZero K] (I J : Finset K) (F G : RatFunc K)
    (m d : ℕ) (hm : 0<m) (hd : 0<d) (hf : F≠0) (hg : G≠0)
    (hF : infinityOrder F=-(m:ℤ)) (hG : infinityOrder G=-((d*m:ℕ):ℤ))
    (s : Finset ι) (w : ι→K) (c : ι→Col n) (W : ℤ)
    (hw : ∀ i∈s,integerWeight I.card J.card d (c i)≤W)
    (hz : coefficient I J F G s w c=0) :
    tiedSum I.card J.card d W s w c
      ((G.num.leadingCoeff/G.denom.leadingCoeff)/(F.num.leadingCoeff/F.denom.leadingCoeff)^d)=0 := by
  have hx := infRatAlg_exact F hf
  have hy := infRatAlg_exact G hg
  rw [hF] at hx
  rw [hG] at hy
  have ha : (infRatAlg F).coeff (-(m:ℤ))≠0 := hx.2.trans_ne
    (div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf))
      (Polynomial.leadingCoeff_ne_zero.mpr F.denom_ne_zero))
  have hb : (infRatAlg G).coeff (-((d*m:ℕ):ℤ))≠0 := hy.2.trans_ne
    (div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hg))
      (Polynomial.leadingCoeff_ne_zero.mpr G.denom_ne_zero))
  have h := tiedLocal I J m d hm hd hx.1 hy.1 ha hb s w c W hw
  dsimp only at h
  rw [← infinityTransport,hz,map_zero,mul_zero,HahnSeries.coeff_zero] at h
  have hp : poleScalar I.card m ((infRatAlg F).coeff (-(m:ℤ)))≠0 :=
    div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hm))) ha)
      (pow_ne_zero _ ha)
  have hC := mul_ne_zero (pow_ne_zero n hp) (zpow_ne_zero W ha)
  have e := (mul_eq_zero.mp h.symm).resolve_left hC
  rw [hx.2,hy.2] at e
  exact e

/-- Closed finite-correct integer kernel on the actual single-pole
pair: all tied top terms must cancel in the true leading ratio. -/
theorem singlePole_closed_tied_zero [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (I J : Finset K) (F G : InfinityPoleMap K)
    (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional I J F G).card≤1) (d : ℕ) (hd : 0<d)
    (hD : G.M=d*F.M) (A B : ℕ) (hn : 0<n) (hA : 0<A) (hB : 0<B)
    (s : Finset ι) (w : ι→K) (c : ι→Col n) (W : ℤ)
    (ht : TaylorOK I J A B s w c)
    (hw : ∀ i∈s,integerWeight I.card J.card d (c i)≤W)
    (hbudget : (F.M:ℤ)*W≤ closedWeightBudget I.card J.card F.M G.M n A B) :
    tiedSum I.card J.card d W s w c
      ((G.map.num.leadingCoeff/G.map.denom.leadingCoeff)/
        (F.map.num.leadingCoeff/F.map.denom.leadingCoeff)^d)=0 := by
  have hQF : F.Q=0 := by
    have h := poleTotal F (∅:Finset K) (by simp [hFP])
    simpa using h.symm
  have hQG : G.Q=0 := by
    have h := poleTotal G (∅:Finset K) (by simp [hGP])
    simpa using h.symm
  have hF : infinityOrder F.map=-(F.M:ℤ) := by
    change -((F.M:ℤ)-(F.Q:ℤ))=_
    rw [hQF,Nat.cast_zero,sub_zero]
  have hG : infinityOrder G.map=-((d*F.M:ℕ):ℤ) := by
    change -((G.M:ℤ)-(G.Q:ℤ))=_
    rw [hQG,Nat.cast_zero,sub_zero,hD]
  have hm : 0<(F.M:ℤ) := by exact_mod_cast F.M_pos
  have hz := singlePole_closed_weight_vanishes I J F G hFP hGP hj A B hn hA hB
    s w c ht (by
      intro i hi
      calc
        weight I.card J.card (c i) (F.M:ℤ) (G.M:ℤ) =
            (F.M:ℤ)*integerWeight I.card J.card d (c i) := by rw [hD,actualWeight]
        _ ≤ (F.M:ℤ)*W := mul_le_mul_of_nonneg_left (hw i hi) hm.le
        _ ≤ _ := hbudget)
  exact tiedLeading_zero I J F.map G.map F.M d F.M_pos hd (mapNe F) (mapNe G)
    hF hG s w c W hw hz

end
end Conjectures.Erdos.P931.IntegerTiedLeading

#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.actualWeight
#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.poleLog_exact
#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.clearedLead_exact
#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.scalarFactor
#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.tiedLocal
#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.tiedLeading_zero
#print axioms Conjectures.Erdos.P931.IntegerTiedLeading.singlePole_closed_tied_zero
