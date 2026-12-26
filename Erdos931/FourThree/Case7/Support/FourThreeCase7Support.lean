module
public import Erdos931.FourThree.Case7.Support.FourThreeCase7SupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7Admissible (m d : ℤ) (hl : 3*m < 2*d) (hr : d < 2*m) :
    admissible m d 6 3 (Finset.univ : Finset (Fin case7LowList.length)) case7LowCol case7Top := by
  have mp : 0 < m := by omega
  constructor
  · norm_num [weight, case7Top]
    omega
  intro k _
  left
  have h := case7ColumnOK k
  unfold Case7ColumnOK at h
  obtain ⟨_, _, _, hleft, hright, hstrict⟩ := h
  exact columnStrictOpen (case7LowCol k) case7Top (a:=3) (b:=2) (c:=2) (h:=1)
    (m:=m) (d:=d) (by norm_num) (by norm_num) mp hl (by simpa only [one_mul] using hr) hleft hright hstrict

#print axioms case7Admissible

end Conjectures.Erdos.P931.FourThree
