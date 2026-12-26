module
public import Conjectures.Erdos.P931.ParameterLine

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def margin (m d n A B E C : ℤ) :=
  E*m+C*d < (3*n-4*A)*m-3*B*d

theorem cover {m d : ℤ} (hm : m < d) (hd : d < 2*m) :
    (5*d < 6*m ∧ margin m d 15 2 4 38 (-13)) ∨
    (5*d = 6*m ∧ margin m d 16 3 4 31 (-8)) ∨
    (6*m < 5*d ∧ 3*d < 4*m ∧ margin m d 20 4 5 40 (-12)) ∨
    (3*d = 4*m ∧ margin m d 21 5 4 44 (-13)) ∨
    (4*m < 3*d ∧ 2*d < 3*m ∧ margin m d 18 4 3 42 (-12)) ∨
    (2*d = 3*m ∧ margin m d 19 6 3 16 2) ∨
    (3*m < 2*d ∧ margin m d 21 6 3 42 (-11)) := by
  unfold margin
  norm_num
  omega

theorem strictInside {a b c h m d u v : ℤ}
    (hb : 0 < b) (hh : 0 < h) (mp : 0 < m)
    (left : a*m < b*d) (right : h*d < c*m)
    (l : 0 ≤ b*u+a*v) (r : 0 ≤ h*u+c*v)
    (strict : 0 < b*u+a*v ∨ 0 < h*u+c*v) :
    0 < u*m+v*d := by
  rcases lt_trichotomy v 0 with t | t | t
  · apply pos_of_mul_pos_right _ hh.le
    nlinarith [mul_nonneg mp.le r, mul_pos_of_neg_of_neg (sub_neg.mpr right) t]
  · subst v
    simp only [mul_zero,zero_mul,add_zero] at strict ⊢
    rcases strict with s | s
    · exact mul_pos (pos_of_mul_pos_right s hb.le) mp
    · exact mul_pos (pos_of_mul_pos_right s hh.le) mp
  · apply pos_of_mul_pos_right _ hb.le
    nlinarith [mul_nonneg mp.le l, mul_pos (sub_pos.mpr left) t]

#print axioms cover
#print axioms strictInside
end Conjectures.Erdos.P931.FourThree
