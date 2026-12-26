module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderLocal

@[expose] public section

/-!
# True leading orders of the general first-order interpolating differential

The full product of actual label differences is used at both finite
poles and infinity. A strictly dominant original column has nonzero
leading coefficient. There is no separate formal leading variable.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

def localLog (I : Finset K) (X : LS K) : LS K :=
  LaurentSeries.derivative K X / ∏ i ∈ I, (X-seriesConstant i)

theorem localMarked (I : Finset K) (F : RatFunc K) (a : K) :
    localRatAlg a (markedLogForm I F) = localLog I (localRatAlg a F) := by
  simp only [markedLogForm,localLog,map_div₀,localRatDerivative_commutes,map_prod,
    map_sub,localRatAlg_constant]

theorem inverseMarked (I : Finset K) (F : RatFunc K) :
    inverseJacobian * infRatAlg (markedLogForm I F) = localLog I (infRatAlg F) := by
  simp only [markedLogForm,localLog,map_div₀,map_prod,map_sub,AlgHom.commutes,
    constantAlg,infRatDerivative_commutes,inverseJacobian,mul_div_assoc]

theorem prodLeading (S : Finset ι) (v : ι → LS K) (r : ℤ) (a : K)
    (h : ∀ i ∈ S, jetOrder r (v i) ∧ (v i).coeff r = a) :
    jetOrder ((S.card:ℤ)*r) (∏ i ∈ S,v i) ∧
      (∏ i ∈ S,v i).coeff ((S.card:ℤ)*r) = a^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Finset.prod_empty,Nat.cast_zero,zero_mul,pow_zero]
    constructor
    · intro j hj
      simp [HahnSeries.coeff_one,ne_of_lt hj]
    · simp [HahnSeries.coeff_one]
  | @insert i S hi ih =>
    obtain ⟨h1,h2⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨q1,q2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      show ((S.card+1:ℕ):ℤ)*r = r+(S.card:ℤ)*r by push_cast; ring]
    exact ⟨jetOrder_mul h1 q1,by rw [coeff_mul_at_bound h1 q1,h2,q2,pow_succ,mul_comm]⟩

theorem poleLog [CharZero K] (I : Finset K) {X : LS K} {m : ℤ}
    (hm : 0 < m) (hx : jetOrder (-m) X) (hc : X.coeff (-m) ≠ 0) :
    jetOrder (((I.card:ℤ)-1)*m-1) (localLog I X) ∧
      (localLog I X).coeff (((I.card:ℤ)-1)*m-1) ≠ 0 := by
  let v (i : K) := X-seriesConstant i
  have h (i : K) (_ : i ∈ I) : jetOrder (-m) (v i) ∧ (v i).coeff (-m) = X.coeff (-m) := by
    have e := seriesConstant_order i
    exact ⟨jetOrder_sub hx (lower e (by omega)),by
      simp only [v,HahnSeries.coeff_sub,e (-m) (by omega),sub_zero]⟩
  obtain ⟨q,r⟩ := prodLeading I v (-m) (X.coeff (-m)) h
  have qnz : (∏ i ∈ I,v i).coeff ((I.card:ℤ)*(-m)) ≠ 0 := r.trans_ne (pow_ne_zero _ hc)
  have E := poleEulerLeading q qnz hx hc (by omega : -m ≠ 0)
  rw [show -m-1-(I.card:ℤ)*(-m)=((I.card:ℤ)-1)*m-1 by ring] at E
  exact ⟨E.1,E.2.trans_ne (div_ne_zero (mul_ne_zero (by exact_mod_cast (show -m ≠ 0 by omega)) hc) qnz)⟩

/-- Actual pole weights of the original columns (the same columns
whose Taylor coefficients are collected in Core). -/
def weight (k l : ℕ) (c : Col n) (m d : ℤ) : ℤ :=
  ((c.u:ℤ)+((k:ℤ)-1)*c.s)*m+((c.v:ℤ)-((l:ℤ)-1)*c.s)*d

theorem clearedLead (k l : ℕ) (c : Col n) {X Y o p : LS K} {m d : ℤ}
    (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (ho : jetOrder (((k:ℤ)-1)*m-1) o) (hp : jetOrder (((l:ℤ)-1)*d-1) p)
    (xc : X.coeff (-m) ≠ 0) (yc : Y.coeff (-d) ≠ 0)
    (oc : o.coeff (((k:ℤ)-1)*m-1) ≠ 0) (pc : p.coeff (((l:ℤ)-1)*d-1) ≠ 0) :
    let r := (n:ℤ)*(((k:ℤ)-1)*m-1)-weight k l c m d
    jetOrder r (clearedMono c X Y o p) ∧ (clearedMono c X Y o p).coeff r ≠ 0 := by
  obtain ⟨a,ac⟩ := polePowLeading X hx c.u
  obtain ⟨b,bc⟩ := polePowLeading Y hy c.v
  obtain ⟨f,fc⟩ := polePowLeading o ho (n-c.s)
  obtain ⟨g,gc⟩ := polePowLeading p hp c.s
  have hxy := jetOrder_mul a b
  have ho' := jetOrder_mul f hxy
  have h := jetOrder_mul ho' g
  have e := coeff_mul_at_bound ho' g
  rw [coeff_mul_at_bound f hxy,coeff_mul_at_bound a b,ac,bc,fc,gc] at e
  have q : ((n-c.s:ℕ):ℤ)*(((k:ℤ)-1)*m-1) +
      ((c.u:ℤ)*(-m)+(c.v:ℤ)*(-d)) +(c.s:ℤ)*(((l:ℤ)-1)*d-1)
      = (n:ℤ)*(((k:ℤ)-1)*m-1)-weight k l c m d := by
    rw [Nat.cast_sub c.bound]
    unfold weight
    ring
  rw [q] at h e
  exact ⟨h,e.trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ oc)
    (mul_ne_zero (pow_ne_zero _ xc) (pow_ne_zero _ yc))) (pow_ne_zero _ pc))⟩

theorem poleSum [CharZero K] (I J : Finset K) {X Y : LS K} {m d : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (xc : X.coeff (-m) ≠ 0) (yc : Y.coeff (-d) ≠ 0)
    (top : Col n) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (h : ∀ i ∈ s, weight I.card J.card (c i) m d < weight I.card J.card top m d) :
    let ψ := clearedEval (withTop s) (fun i => seriesConstant (plus 1 w i)) (plus top c)
      X Y (localLog I X) (localLog J Y)
    let r := (n:ℤ)*(((I.card:ℤ)-1)*m-1)-weight I.card J.card top m d
    jetOrder r ψ ∧ ψ.coeff r ≠ 0 := by
  obtain ⟨ho,oc⟩ := poleLog I hm hx xc
  obtain ⟨hp,pc⟩ := poleLog J hd hy yc
  let r := (n:ℤ)*(((I.card:ℤ)-1)*m-1)-weight I.card J.card top m d
  let v (u : Col n) := clearedMono u X Y (localLog I X) (localLog J Y)
  have ht := clearedLead I.card J.card top hx hy ho hp xc yc oc pc
  have rest : jetOrder (r+1) (∑ i ∈ s, seriesConstant (w i)*v (c i)) := by
    apply orderSum
    intro i hi
    have a := clearedLead I.card J.card (c i) hx hy ho hp xc yc oc pc
    have b := jetOrder_mul (seriesConstant_order (w i)) a.1
    apply lower b
    dsimp [r]
    linarith [h i hi]
  dsimp only
  unfold clearedEval
  rw [withTopSum]
  simp only [plus,show seriesConstant (1:K) = 1 from HahnSeries.single_zero_one,one_mul]
  change jetOrder r (v top+∑ i ∈ s,seriesConstant (w i)*v (c i)) ∧
    (v top+∑ i ∈ s,seriesConstant (w i)*v (c i)).coeff r ≠ 0
  refine ⟨orderAdd ht.1 (lower rest (by omega)),?_⟩
  rw [HahnSeries.coeff_add,rest r (by omega),add_zero]
  exact ht.2

theorem scaleMono {R : Type*} [CommSemiring R] (c : Col n) (X Y o p J : R) :
    clearedMono c X Y (J*o) (J*p)=J^n*clearedMono c X Y o p := by
  unfold clearedMono
  rw [mul_pow,mul_pow]
  calc
    _ = (J^(n-c.s)*J^c.s)*(o^(n-c.s)*(X^c.u*Y^c.v)*p^c.s) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel c.bound]

theorem infinityTransport (I J : Finset K) (F G : RatFunc K) (s : Finset ι) (w : ι → K)
    (c : ι → Col n) :
    inverseJacobian^n*infRatAlg (coefficient I J F G s w c) =
      clearedEval s (fun i => seriesConstant (w i)) c (infRatAlg F) (infRatAlg G)
        (localLog I (infRatAlg F)) (localLog J (infRatAlg G)) := by
  rw [← inverseMarked I F,← inverseMarked J G]
  unfold coefficient clearedEval
  simp only [map_sum,map_mul,AlgHom.commutes,constantAlg,clearedMono,map_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]
  exact congrArg (fun v => seriesConstant (w i)*v) (scaleMono (c i) _ _ _ _ _).symm

theorem infinityLead (f : RatFunc K) (hf : f ≠ 0) :
    jetOrder (infinityOrder f) (infRatAlg f) ∧
      (infRatAlg f).coeff (infinityOrder f) ≠ 0 := by
  have h := infRatAlg_exact f hf
  exact ⟨h.1,h.2.trans_ne (div_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf))
    (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero))⟩

theorem infinityExact (ψ : RatFunc K) {j : ℤ}
    (h : jetOrder j (inverseJacobian^n * infRatAlg ψ))
    (hc : (inverseJacobian^n * infRatAlg ψ).coeff j ≠ 0) :
    ψ ≠ 0 ∧ infinityOrder ψ - 2*n = j := by
  have hz : ψ ≠ 0 := by
    intro e
    simp [e] at hc
  obtain ⟨a,b⟩ := infinityLead ψ hz
  have u : jetOrder (-2) (inverseJacobian (K := K)) := by
    intro t ht
    simp [inverseJacobian,ne_of_lt ht]
  have v : (inverseJacobian (K := K)).coeff (-2) ≠ 0 := by simp [inverseJacobian]
  obtain ⟨q,qc⟩ := polePowLeading _ u n
  have p := jetOrder_mul q a
  have e := coeff_mul_at_bound q a
  rw [qc] at e
  have e' := exactOrder_of_coeff p (e.trans_ne (mul_ne_zero (pow_ne_zero _ v) b))
  rw [exactOrder_of_coeff h hc] at e'
  exact ⟨hz,by omega⟩

theorem infinityCoefficient [CharZero K] (I J : Finset K) {F G : RatFunc K} {m d : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hf : F ≠ 0) (hg : G ≠ 0)
    (fm : infinityOrder F = -m) (gd : infinityOrder G = -d)
    (top : Col n) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (h : ∀ i ∈ s, weight I.card J.card (c i) m d < weight I.card J.card top m d) :
    let ψ := coefficient I J F G (withTop s) (plus 1 w) (plus top c)
    ψ ≠ 0 ∧ infinityOrder ψ-2*n = (n:ℤ)*(((I.card:ℤ)-1)*m-1)-weight I.card J.card top m d := by
  have x := infinityLead F hf
  have y := infinityLead G hg
  rw [fm] at x
  rw [gd] at y
  have e := poleSum I J hm hd x.1 y.1 x.2 y.2 top s w c h
  dsimp only at e
  rw [← infinityTransport] at e
  exact infinityExact _ e.1 e.2

theorem finiteCoefficient [CharZero K] (I J : Finset K) (a : K) {F G : RatFunc K} {m d : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hf : F ≠ 0) (hg : G ≠ 0)
    (fm : finiteOrder F a = -m) (gd : finiteOrder G a = -d)
    (top : Col n) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (h : ∀ i ∈ s, weight I.card J.card (c i) m d < weight I.card J.card top m d)
    (nz : coefficient I J F G (withTop s) (plus 1 w) (plus top c) ≠ 0) :
    (n:ℤ)*(((I.card:ℤ)-1)*m-1)-weight I.card J.card top m d ≤
      finiteOrder (coefficient I J F G (withTop s) (plus 1 w) (plus top c)) a := by
  have x := localExact a hf
  have y := localExact a hg
  rw [fm] at x
  rw [gd] at y
  apply localBound a nz
  rw [localCoefficient,localMarked,localMarked]
  exact (poleSum I J hm hd x.1 y.1 x.2 y.2 top s w c h).1

#print axioms localMarked
#print axioms inverseMarked
#print axioms prodLeading
#print axioms poleLog
#print axioms clearedLead
#print axioms poleSum
#print axioms infinityTransport
#print axioms infinityExact
#print axioms infinityCoefficient
#print axioms finiteCoefficient
end
end Conjectures.Erdos.P931.GeneralFirstOrder

