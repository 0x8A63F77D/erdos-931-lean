module
public import Conjectures.Erdos.P931.FourThreeCases
public import Conjectures.Erdos.P931.FourThreeWeights

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {n : ℕ}

def columnE (a : Col n) : ℤ :=
  (a.u:ℤ)+3*a.s+6*a.t

def columnH (a : Col n) : ℤ :=
  (a.v:ℤ)-2*a.s-2*a.t

theorem columnWeightDiff (low top : Col n) (m d : ℤ) :
    weight top m d - weight low m d =
      m*(columnE top-columnE low)+d*(columnH top-columnH low) := by
  unfold weight columnE columnH
  ring

/-- Affine weight strictness on the entire open rational slope interval,
from actual certified endpoint weights, with no trial slope or degree. -/
theorem columnStrictOpen (low top : Col n) {a b c h m d : ℤ}
    (hb : 0<b) (hh : 0<h) (hm : 0<m) (left : a*m<b*d) (right : h*d<c*m)
    (hl : weight low b a ≤ weight top b a)
    (hr : weight low h c ≤ weight top h c)
    (hs : weight low b a < weight top b a ∨ weight low h c < weight top h c) :
    weight low m d < weight top m d := by
  let u := columnE top-columnE low
  let v := columnH top-columnH low
  have eq (M D : ℤ) :
      weight top M D - weight low M D = M*u+D*v :=
    columnWeightDiff low top M D
  have hleft : 0≤b*u+a*v := by
    rw [← eq b a]
    exact sub_nonneg.mpr hl
  have hright : 0≤h*u+c*v := by
    rw [← eq h c]
    exact sub_nonneg.mpr hr
  have hstrict : 0<b*u+a*v ∨ 0<h*u+c*v := by
    rcases hs with hsL | hsR
    · left
      rw [← eq b a]
      exact sub_pos.mpr hsL
    · right
      rw [← eq h c]
      exact sub_pos.mpr hsR
  have hp := strictInside hb hh hm left right hleft hright hstrict
  have hp' : 0<m*u+d*v := by simpa only [mul_comm u m,mul_comm v d] using hp
  rw [← eq m d] at hp'
  exact sub_pos.mp hp'

/-- Exact transfer to any positive integral multiple of a singleton slope. -/
theorem columnWeight_sameRatio (a0 : Col n) {b a m d : ℤ}
    (h : b*d=a*m) :
    weight a0 m d*b = weight a0 b a*m := by
  unfold weight
  linear_combination ((a0.v:ℤ)-2*a0.s-2*a0.t)*h

theorem columnStrictAtRatio (low top : Col n) {b a m d : ℤ}
    (hb : 0<b) (hm : 0<m) (h : b*d=a*m)
    (hl : weight low b a < weight top b a) :
    weight low m d < weight top m d := by
  apply lt_of_mul_lt_mul_right _ hb.le
  rw [columnWeight_sameRatio low h,columnWeight_sameRatio top h]
  exact mul_lt_mul_of_pos_right hl hm

theorem columnEqAtRatio (low top : Col n) {b a m d : ℤ}
    (hb : b≠0) (h : b*d=a*m)
    (hl : weight low b a = weight top b a) :
    weight low m d = weight top m d := by
  apply mul_right_cancel₀ hb
  rw [columnWeight_sameRatio low h,columnWeight_sameRatio top h,hl]

#print axioms columnWeightDiff
#print axioms columnStrictOpen
#print axioms columnStrictAtRatio
#print axioms columnEqAtRatio

end Conjectures.Erdos.P931.FourThree
