module
public import Conjectures.Erdos.P931.FourThreeTransport
public import Conjectures.Erdos.P931.FourThreeMarks
public import Conjectures.Erdos.P931.FourThreeRegular

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] [CharZero K]

theorem markOfExpansion {X Q : LS K} {i η : K} {n : ℤ}
    (hn : 0 < n) (hx : jetOrder n X) (hc : X.coeff n ≠ 0)
    (he : η ≠ 0) (hq : jetOrder 1 Q) :
    let o := LaurentSeries.derivative K (seriesConstant i + X) /
      (X * (seriesConstant η + Q))
    jetOrder (-1) o ∧ o.coeff (-1) = (n:K)/η := by
  have e : (seriesConstant η + Q).coeff 0 = η := by
    rw [HahnSeries.coeff_add,seriesConstant_coeff,hq _ (by decide),add_zero]
  have d : LaurentSeries.derivative K (seriesConstant i) = 0 := by
    ext j
    rw [coeff_derivative_laurent,HahnSeries.coeff_zero]
    by_cases b : j+1 = 0
    · simp [b]
    simp [seriesConstant,b]
  have h := markResidue hn hx hc (add (seriesConstant_order η)
    (lower hq (by decide : (0:ℤ) ≤ 1))) (by rwa [e])
  rw [e] at h
  dsimp only
  rw [map_add,d,zero_add]
  exact h

theorem factorH {F : Type*} [Field F] (i X : F) (hi : H i = 0) :
    H (i+X) = X*((4*i^3-20*i)+X*(6*i^2-10+4*i*X+X^2)) := by
  unfold H at *
  linear_combination hi

theorem factorL {F : Type*} [Field F] (j Y : F) (hj : L j = 0) :
    L (j+Y) = Y*((3*j^2-4)+Y*(3*j+Y)) := by
  unfold L at *
  linear_combination hj

theorem markH {X : LS K} {i : K} {n : ℤ} (hi : H i = 0)
    (he : 4*i^3-20*i ≠ 0) (hn : 0 < n) (hx : jetOrder n X) (hc : X.coeff n ≠ 0) :
    let F := seriesConstant i + X
    let o := LaurentSeries.derivative K F / H F
    jetOrder (-1) o ∧ o.coeff (-1) = (n:K)/(4*i^3-20*i) := by
  let C := algebraMap K (LS K)
  have co (v : K) : C v = seriesConstant v := by
    unfold C
    rw [LaurentSeries.algebraMap_apply]
    rfl
  have root : H (C i) = 0 := by
    simpa only [H,map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg C hi
  have reg (v : K) : jetOrder 0 (C v) := co v ▸ seriesConstant_order v
  have z := lower hx (by omega : (0:ℤ) ≤ n)
  have t := add (add (reg (6*i^2-10)) (jetOrder_mul (reg (4*i)) z)) (power z 2)
  have q := jetOrder_mul (lower hx (by omega : (1:ℤ) ≤ n)) t
  have h := markOfExpansion (i := i) hn hx hc he q
  dsimp only
  rw [← co, factorH _ _ root]
  simp only [← co,map_sub,map_mul,map_pow,map_ofNat] at h
  exact h

theorem markL {Y : LS K} {j : K} {n : ℤ} (hj : L j = 0)
    (he : 3*j^2-4 ≠ 0) (hn : 0 < n) (hy : jetOrder n Y) (hc : Y.coeff n ≠ 0) :
    let G := seriesConstant j + Y
    let p := LaurentSeries.derivative K G / L G
    jetOrder (-1) p ∧ p.coeff (-1) = (n:K)/(3*j^2-4) := by
  let C := algebraMap K (LS K)
  have co (v : K) : C v = seriesConstant v := by
    unfold C
    rw [LaurentSeries.algebraMap_apply]
    rfl
  have root : L (C j) = 0 := by
    simpa only [L,map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg C hj
  have q := jetOrder_mul (lower hy (by omega : (1:ℤ) ≤ n))
    (add (seriesConstant_order (3*j)) (lower hy (by omega : (0:ℤ) ≤ n)))
  have h := markOfExpansion (i := j) hn hy hc he q
  dsimp only
  rw [← co, factorL _ _ root]
  simp only [← co,map_sub,map_mul,map_pow,map_ofNat] at h
  exact h

omit [CharZero K] in
theorem offH {F : LS K} (hf : jetOrder 0 F) (h : H (F.coeff 0) ≠ 0) :
    jetOrder 0 (LaurentSeries.derivative K F / H F) := by
  have x : residue F (F.coeff 0) := ⟨hf,rfl⟩
  have t : residue (H F) (H (F.coeff 0)) := by
    simpa [H] using ((x.pow 4).sub ((residue.nat 10).mul (x.pow 2))).add (residue.nat 9)
  exact regularQuotient hf t.1 (t.2.trans_ne h)

omit [CharZero K] in
theorem offL {G : LS K} (hg : jetOrder 0 G) (h : L (G.coeff 0) ≠ 0) :
    jetOrder 0 (LaurentSeries.derivative K G / L G) := by
  have y : residue G (G.coeff 0) := ⟨hg,rfl⟩
  have t : residue (L G) (L (G.coeff 0)) := by
    simpa [L] using (y.pow 3).sub ((residue.nat 4).mul y)
  exact regularQuotient hg t.1 (t.2.trans_ne h)

#print axioms offH
#print axioms offL
#print axioms markH
#print axioms markL
#print axioms markOfExpansion
#print axioms factorH
#print axioms factorL
end Conjectures.Erdos.P931.FourThree
