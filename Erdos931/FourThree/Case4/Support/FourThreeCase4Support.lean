module
public import Erdos931.FourThree.Case4.Support.FourThreeCase4SupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4Admissible (m d : ℤ) (mp : 0 < m) (hd : 3*d = 4*m) :
    admissible m d 5 4 (Finset.univ : Finset (Fin case4LowList.length)) case4LowCol case4Top := by
  constructor
  · norm_num [weight, case4Top]
    omega
  intro k _
  left
  have h := case4ColumnOK k
  unfold Case4ColumnOK at h
  exact columnStrictAtRatio (case4LowCol k) case4Top (a:=4) (b:=3)
    (m:=m) (d:=d) (by norm_num) mp hd h.2.2.2

#print axioms case4Admissible

end Conjectures.Erdos.P931.FourThree
