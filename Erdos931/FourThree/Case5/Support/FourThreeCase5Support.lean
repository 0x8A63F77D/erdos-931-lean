module
public import Erdos931.FourThree.Case5.Support.FourThreeCase5SupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5Admissible (m d : ℤ) (hl : 4*m < 3*d) (hr : 2*d < 3*m) :
    admissible m d 4 3 (Finset.univ : Finset (Fin case5LowList.length)) case5LowCol case5Top := by
  have mp : 0 < m := by omega
  constructor
  · norm_num [weight, case5Top]
    omega
  intro k _
  left
  have h := case5ColumnOK k
  unfold Case5ColumnOK at h
  obtain ⟨_, _, _, hleft, hright, hstrict⟩ := h
  exact columnStrictOpen (case5LowCol k) case5Top (a:=4) (b:=3) (c:=3) (h:=2)
    (m:=m) (d:=d) (by norm_num) (by norm_num) mp hl hr hleft hright hstrict

#print axioms case5Admissible

end Conjectures.Erdos.P931.FourThree
