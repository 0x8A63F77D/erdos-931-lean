module
public import Erdos931.FourThree.Case3.Support.FourThreeCase3SupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Admissible (m d : ℤ) (hl : 6*m < 5*d) (hr : 3*d < 4*m) :
    admissible m d 4 5 (Finset.univ : Finset (Fin case3LowList.length)) case3LowCol case3Top := by
  have mp : 0 < m := by omega
  constructor
  · norm_num [weight, case3Top]
    omega
  intro k _
  left
  have h := case3ColumnOK k
  unfold Case3ColumnOK at h
  obtain ⟨_, _, _, hleft, hright, hstrict⟩ := h
  exact columnStrictOpen (case3LowCol k) case3Top (a:=6) (b:=5) (c:=4) (h:=3)
    (m:=m) (d:=d) (by norm_num) (by norm_num) mp hl hr hleft hright hstrict

#print axioms case3Admissible
end Conjectures.Erdos.P931.FourThree
