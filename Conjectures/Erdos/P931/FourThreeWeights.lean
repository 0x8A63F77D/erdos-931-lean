module
public import Conjectures.Erdos.P931.FourThreeTerms
public import Conjectures.Erdos.P931.FourThreePole

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] {n : ℕ} {m d : ℤ}

def weight (c : Col n) (m d : ℤ) :=
  ((c.u:ℤ)+3*c.s+6*c.t)*m + ((c.v:ℤ)-2*c.s-2*c.t)*d

theorem lowerColumn {X Y Z W : LS K} (c : Col n) {L : ℤ}
    (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (hz : jetOrder (2*d-3*m) Z) (hw : jetOrder (2*d-6*m) W)
    (improve : 2*d = 3*m → jetOrder (2*d-6*m+1) W)
    (h : weight c m d < L ∨
      (weight c m d = L ∧ 2*d = 3*m ∧ 0 < c.t)) :
    jetOrder (-L+1) (mono c X Y Z W) := by
  unfold weight at h
  rcases h with a | ⟨a,e,t⟩
  · refine lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power hx c.u)
      (power hy c.v)) (power hz c.s)) (power hw c.t)) ?_
    linarith
  refine lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power hx c.u)
    (power hy c.v)) (power hz c.s)) (power (improve e) c.t)) ?_
  linarith [show (1:ℤ) ≤ c.t by omega]

theorem powerCoeff {X : LS K} {i : ℤ} (hx : jetOrder i X)
    (hc : X.coeff i ≠ 0) (k : ℕ) : (X^k).coeff (k*i) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,coeff_mul_at_bound (power hx k) hx]
    exact mul_ne_zero ih hc

theorem topColumn {X Y Z W : LS K} (c : Col n) (ht : c.t = 0)
    (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (hz : jetOrder (2*d-3*m) Z)
    (x : X.coeff (-m) ≠ 0) (y : Y.coeff (-d) ≠ 0) (z : Z.coeff (2*d-3*m) ≠ 0) :
    jetOrder (-(weight c m d)) (mono c X Y Z W) ∧
      (mono c X Y Z W).coeff (-(weight c m d)) ≠ 0 := by
  rw [show -(weight c m d) = c.u*(-m)+c.v*(-d)+c.s*(2*d-3*m) by
    unfold weight; rw [ht]; push_cast; ring]
  unfold mono
  rw [ht,pow_zero,mul_one]
  have h := jetOrder_mul (power hx c.u) (power hy c.v)
  refine ⟨jetOrder_mul h (power hz c.s), ?_⟩
  rw [coeff_mul_at_bound h (power hz c.s),coeff_mul_at_bound (power hx c.u) (power hy c.v)]
  exact mul_ne_zero (mul_ne_zero (powerCoeff hx x _) (powerCoeff hy y _)) (powerCoeff hz z _)

theorem poleSum {X Y o p : LS K} (c : Col n) (ht : c.t = 0)
    (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (x : X.coeff (-m) ≠ 0) (y : Y.coeff (-d) ≠ 0)
    (ho : jetOrder (3*m-1) o) (hp : jetOrder (2*d-1) p)
    (a : o.coeff (3*m-1) ≠ 0) (b : p.coeff (2*d-1) ≠ 0)
    {ι : Type*} (s : Finset ι) (w : ι → K) (l : ι → Col n)
    (h : ∀ i ∈ s, weight (l i) m d < weight c m d ∨
      (weight (l i) m d = weight c m d ∧ 2*d = 3*m ∧ 0 < (l i).t)) :
    let P := mono c X Y (R o p) (S o p) +
      ∑ i ∈ s, seriesConstant (w i) * mono (l i) X Y (R o p) (S o p)
    let j := (n:ℤ)*(3*m-1) - weight c m d
    jetOrder j (o^n * P) ∧ (o^n * P).coeff j ≠ 0 := by
  obtain ⟨z,nz,t,_,imp⟩ := poleJets ho hp a b
  obtain ⟨u,v⟩ := topColumn (W := S o p) c ht hx hy z x y nz
  have q := sumOrder (n := -weight c m d+1) s
    (fun i => seriesConstant (w i) * mono (l i) X Y (R o p) (S o p)) (by
      intro i hi
      simpa only [zero_add] using jetOrder_mul (seriesConstant_order (w i))
        (lowerColumn (l i) hx hy z t imp (h i hi)))
  have e := add u (lower q (by omega : -weight c m d ≤ -weight c m d+1))
  dsimp only
  rw [sub_eq_add_neg _ (weight c m d)]
  refine ⟨jetOrder_mul (power ho n) e, ?_⟩
  rw [coeff_mul_at_bound (power ho n) e,HahnSeries.coeff_add,q _ (by omega),add_zero]
  exact mul_ne_zero (powerCoeff ho a n) v

#print axioms poleSum
#print axioms lowerColumn
#print axioms topColumn
end Conjectures.Erdos.P931.FourThree
