module
public import Erdos931.FourThree.First.Support.FourThreeFirstSupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstAdmissible (m d : ℤ) (hm : m < d) (hd : 5*d < 6*m) :
    admissible m d 2 4 (Finset.univ : Finset (Fin firstLowList.length)) firstLowCol firstTop := by
  have mp : 0 < m := by omega
  constructor
  · norm_num [weight, firstTop]
    omega
  intro k _
  left
  have h := firstColumnOK k
  unfold FirstColumnOK at h
  obtain ⟨_, _, _, hl, hr, hs⟩ := h
  exact columnStrictOpen (firstLowCol k) firstTop (a:=1) (b:=1) (c:=6) (h:=5)
    (m:=m) (d:=d) (by norm_num) (by norm_num) mp (by simpa using hm) hd hl hr hs

#print axioms firstAdmissible
end Conjectures.Erdos.P931.FourThree
