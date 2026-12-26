module
public import Conjectures.Erdos.P931.FourThreeInfinity
public import Conjectures.Erdos.P931.FourThreeTransport
public import Conjectures.Erdos.P931.FourThreeWeights

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

theorem infinityTransport (F G : RatFunc K) (s : Finset ι) (w : ι → K) (c : ι → Col n) :
    let X := atInf F
    let Y := atInf G
    let o := LaurentSeries.derivative K X / H X
    let p := LaurentSeries.derivative K Y / L Y
    jac^n * atInf (coefficient F G s w c) =
      o^n * ∑ i ∈ s, seriesConstant (w i) * mono (c i) X Y (R o p) (S o p) := by
  let f := rationalDerivative F / H F
  let g := rationalDerivative G / L G
  have j : (jac : LS K) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero jacLead.2
  have e (v : K) : atInf (algebraMap K (RatFunc K) v) = seriesConstant v := by
    rw [AlgHom.commutes,LaurentSeries.algebraMap_apply]
    rfl
  have a : LaurentSeries.derivative K (atInf F) / H (atInf F) = jac * atInf f := by
    simp only [chainRat,f,H,map_div₀,map_add,map_sub,map_pow,map_mul,map_ofNat,mul_div_assoc]
  have b : LaurentSeries.derivative K (atInf G) / L (atInf G) = jac * atInf g := by
    simp only [chainRat,g,L,map_div₀,map_sub,map_pow,map_mul,map_ofNat,mul_div_assoc]
  have z : R (jac * atInf f) (jac * atInf g) = atInf (g/f) := by
    rw [R,map_div₀ atInf g f,mul_div_mul_left _ _ j]
  have t : S (jac * atInf f) (jac * atInf g) =
      atInf (1/f * rationalDerivative (g/f)) := by
    rw [S,z,chainRat,map_mul,map_div₀ atInf 1 f,map_one]
    simp only [one_div,mul_inv]
    calc
      _ = (jac⁻¹ * jac) * ((atInf f)⁻¹ * atInf (rationalDerivative (g/f))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ j,one_mul]
  dsimp only
  rw [a,b,z,t,mul_pow,mul_assoc]
  unfold coefficient
  simp only [f,g,map_mul,map_pow,map_sum,e,mono]

theorem infinityExact (ψ : RatFunc K) {j : ℤ}
    (h : jetOrder j (jac^n * atInf ψ)) (hc : (jac^n * atInf ψ).coeff j ≠ 0) :
    ψ ≠ 0 ∧ infinityOrder ψ - 2*n = j := by
  have hz : ψ ≠ 0 := by
    intro e
    simp [e] at hc
  obtain ⟨a,b⟩ := infinityLead ψ hz
  obtain ⟨u,v⟩ := jacLead (K := K)
  have q := power u n
  have p := jetOrder_mul q a
  have r := coeff_mul_at_bound q a
  have e := exactOrder_of_coeff p (r.trans_ne (mul_ne_zero (powerCoeff u v n) b))
  rw [exactOrder_of_coeff h hc] at e
  exact ⟨hz,by omega⟩

theorem poleH [CharZero K] {X : LS K} {m : ℤ} (hm : 0 < m)
    (hx : jetOrder (-m) X) (hc : X.coeff (-m) ≠ 0) :
    let o := LaurentSeries.derivative K X / H X
    jetOrder (3*m-1) o ∧ o.coeff (3*m-1) ≠ 0 := by
  have reg (k : ℕ) : jetOrder 0 (k : LS K) := by
    have e := seriesConstant_order (k : K)
    rw [show seriesConstant (k:K) = algebraMap K (LS K) k by
      rw [LaurentSeries.algebraMap_apply]; rfl, map_natCast] at e
    exact e
  have q : jetOrder (-4*m+1) ((9:LS K)-10*X^2) := by
    have h := jetOrder_mul (reg 10) (power hx 2)
    push_cast at h
    apply jetOrder_sub
    · exact lower (by simpa using reg 9 : jetOrder 0 (9:LS K)) (by omega)
    exact lower (by simpa using h : jetOrder (2 * -m) (10*X^2)) (by omega)
  have h := poleForm hm hx hc 4 q
  rw [show H X = X^4+(9-10*X^2) by unfold H; ring]
  exact h

theorem poleL [CharZero K] {Y : LS K} {d : ℤ} (hd : 0 < d)
    (hy : jetOrder (-d) Y) (hc : Y.coeff (-d) ≠ 0) :
    let p := LaurentSeries.derivative K Y / L Y
    jetOrder (2*d-1) p ∧ p.coeff (2*d-1) ≠ 0 := by
  have e := seriesConstant_order (4 : K)
  rw [show seriesConstant (4:K) = algebraMap K (LS K) 4 by
    rw [LaurentSeries.algebraMap_apply]; rfl, map_ofNat] at e
  have q : jetOrder (-3*d+1) ((0:LS K)-4*Y) :=
    jetOrder_sub (jetOrder_zero _) (lower (jetOrder_mul e hy) (by omega))
  have h := poleForm hd hy hc 3 q
  rw [show L Y = Y^3+(0-4*Y) by unfold L; ring]
  exact h

def withTop (s : Finset ι) : Finset (Option ι) :=
  ⟨none ::ₘ (s.val.map some), by
    rw [Multiset.nodup_cons]
    exact ⟨by simp,s.nodup.map (Option.some_injective ι)⟩⟩

def plus {α : Type*} (u : α) (l : ι → α) : Option ι → α
  | none => u
  | some i => l i

theorem withTopSum (s : Finset ι) (v : Option ι → LS K) :
    ∑ i ∈ withTop s, v i = v none + ∑ i ∈ s, v (some i) := by
  simp only [withTop,Finset.sum,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map,Function.comp_def]

theorem actualPole [CharZero K] {X Y : LS K} {m d : ℤ} (hm : 0 < m) (hd : 0 < d)
    (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (x : X.coeff (-m) ≠ 0) (y : Y.coeff (-d) ≠ 0)
    (c : Col n) (ht : c.t = 0) (s : Finset ι) (w : ι → K) (l : ι → Col n)
    (h : ∀ i ∈ s, weight (l i) m d < weight c m d ∨
      (weight (l i) m d = weight c m d ∧ 2*d = 3*m ∧ 0 < (l i).t)) :
    let o := LaurentSeries.derivative K X / H X
    let p := LaurentSeries.derivative K Y / L Y
    let φ := o^n * ∑ i ∈ withTop s, seriesConstant (plus 1 w i) *
      mono (plus c l i) X Y (R o p) (S o p)
    let j := (n:ℤ)*(3*m-1) - weight c m d
    jetOrder j φ ∧ φ.coeff j ≠ 0 := by
  obtain ⟨a,b⟩ := poleH hm hx x
  obtain ⟨e,f⟩ := poleL hd hy y
  dsimp only
  rw [withTopSum]
  simp only [plus,show seriesConstant (1:K) = 1 from HahnSeries.single_zero_one,one_mul]
  exact poleSum c ht hx hy x y a e b f s w l h

theorem infinityCoefficient [CharZero K] {F G : RatFunc K} {m d : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hf : F ≠ 0) (hg : G ≠ 0)
    (fm : infinityOrder F = -m) (gd : infinityOrder G = -d)
    (c : Col n) (ht : c.t = 0) (s : Finset ι) (w : ι → K) (l : ι → Col n)
    (h : ∀ i ∈ s, weight (l i) m d < weight c m d ∨
      (weight (l i) m d = weight c m d ∧ 2*d = 3*m ∧ 0 < (l i).t)) :
    let ψ := coefficient F G (withTop s) (plus 1 w) (plus c l)
    ψ ≠ 0 ∧ infinityOrder ψ - 2*n = (n:ℤ)*(3*m-1) - weight c m d := by
  have x := infinityLead F hf
  have y := infinityLead G hg
  rw [fm] at x
  rw [gd] at y
  have t := actualPole hm hd x.1 y.1 x.2 y.2 c ht s w l h
  dsimp only at t
  rw [← infinityTransport] at t
  exact infinityExact _ t.1 t.2

theorem finiteCoefficient [CharZero K] (u : K) {F G : RatFunc K} {m d : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hf : F ≠ 0) (hg : G ≠ 0)
    (fm : finiteOrder F u = -m) (gd : finiteOrder G u = -d)
    (c : Col n) (ht : c.t = 0) (s : Finset ι) (w : ι → K) (l : ι → Col n)
    (h : ∀ i ∈ s, weight (l i) m d < weight c m d ∨
      (weight (l i) m d = weight c m d ∧ 2*d = 3*m ∧ 0 < (l i).t))
    (nz : coefficient F G (withTop s) (plus 1 w) (plus c l) ≠ 0) :
    (n:ℤ)*(3*m-1) - weight c m d ≤
      finiteOrder (coefficient F G (withTop s) (plus 1 w) (plus c l)) u := by
  have lead (f : RatFunc K) (a : ℤ) (e : f ≠ 0) (v : finiteOrder f u = -a) :
      jetOrder (-a) (localRatAlg u f) ∧ (localRatAlg u f).coeff (-a) ≠ 0 := by
    have q : (localRatAlg u f).order = -a := by
      rw [localRatAlg_eq,ratLocalSeries_order u f e,v]
    have nzf := (map_ne_zero_iff _ (localRatAlg_injective u)).mpr e
    rw [← q]
    exact ⟨jetOrder_of_order le_rfl,fun h => nzf (HahnSeries.coeff_order_eq_zero.mp h)⟩
  obtain ⟨a,b⟩ := lead F m hf fm
  obtain ⟨e,f⟩ := lead G d hg gd
  apply finiteBound u nz
  rw [transport]
  exact (actualPole hm hd a e b f c ht s w l h).1

#print axioms finiteCoefficient
#print axioms infinityCoefficient
#print axioms actualPole
#print axioms poleL
#print axioms poleH
#print axioms infinityTransport
#print axioms infinityExact
end Conjectures.Erdos.P931.FourThree
