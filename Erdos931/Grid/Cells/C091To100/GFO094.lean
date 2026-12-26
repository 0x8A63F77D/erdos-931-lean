module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO094
open Finset
noncomputable section

def I : Axis := ⟨[⟨-12,1961990553600⟩,⟨-10,-163499212800⟩,⟨-8,29727129600⟩,⟨-6,-8918138880⟩,⟨-4,3963617280⟩,⟨-2,-2477260800⟩,⟨0,2123366400⟩,⟨2,-2477260800⟩,⟨4,3963617280⟩,⟨6,-8918138880⟩,⟨8,29727129600⟩,⟨10,-163499212800⟩,⟨12,1961990553600⟩],12,1961990553600⟩
def J : Axis := ⟨[⟨-12,1961990553600⟩,⟨-10,-163499212800⟩,⟨-8,29727129600⟩,⟨-6,-8918138880⟩,⟨-4,3963617280⟩,⟨-2,-2477260800⟩,⟨0,2123366400⟩,⟨2,-2477260800⟩,⟨4,3963617280⟩,⟨6,-8918138880⟩,⟨8,29727129600⟩,⟨10,-163499212800⟩,⟨12,1961990553600⟩],12,1961990553600⟩
def base : ℕ := 2^225
def top : Term 3 := ⟨⟨1,9,2,by decide⟩,441229610451214585⟩
def terms : List (Term 3) := [
  ⟨⟨1,1,0,by decide⟩,99736674331008371397193728⟩,
  ⟨⟨3,1,0,by decide⟩,4386014100172124620299008⟩,
  ⟨⟨5,1,0,by decide⟩,66550603433025110817600⟩,
  ⟨⟨7,1,0,by decide⟩,158758996120361956800⟩,
  ⟨⟨1,3,0,by decide⟩,-3666717835289638243335936⟩,
  ⟨⟨3,3,0,by decide⟩,-106085121603034791158656⟩,
  ⟨⟨5,3,0,by decide⟩,-587978551788033978000⟩,
  ⟨⟨1,5,0,by decide⟩,43025992492856670430848⟩,
  ⟨⟨3,5,0,by decide⟩,549823990993763705648⟩,
  ⟨⟨1,7,0,by decide⟩,-156360107055931075440⟩,
  ⟨⟨1,1,1,by decide⟩,19199891990677739083776⟩,
  ⟨⟨3,1,1,by decide⟩,132055251975731506880640⟩,
  ⟨⟨5,1,1,by decide⟩,-15971551907741041606176⟩,
  ⟨⟨7,1,1,by decide⟩,513124374746917533600⟩,
  ⟨⟨1,3,1,by decide⟩,-122768529771262226582016⟩,
  ⟨⟨3,3,1,by decide⟩,-80565003704562555360⟩,
  ⟨⟨5,3,1,by decide⟩,-1743030393508157319384⟩,
  ⟨⟨1,5,1,by decide⟩,14786261606838533011200⟩,
  ⟨⟨3,5,1,by decide⟩,1694164252068223855920⟩,
  ⟨⟨1,7,1,by decide⟩,-463790416727556547200⟩,
  ⟨⟨1,1,2,by decide⟩,-99728103774929737652987904⟩,
  ⟨⟨3,1,2,by decide⟩,3388572649759722763979264⟩,
  ⟨⟨5,1,2,by decide⟩,-33606117452233389633856⟩,
  ⟨⟨7,1,2,by decide⟩,56012529404249125136⟩,
  ⟨⟨9,1,2,by decide⟩,336022902381326160⟩,
  ⟨⟨1,3,2,by decide⟩,-4117346697110933833106560⟩,
  ⟨⟨3,3,2,by decide⟩,84366107030142622096880⟩,
  ⟨⟨5,3,2,by decide⟩,-204836378435407790500⟩,
  ⟨⟨7,3,2,by decide⟩,-1459311270660323080⟩,
  ⟨⟨1,5,2,by decide⟩,-52985608596149151402480⟩,
  ⟨⟨3,5,2,by decide⟩,184111704181570533420⟩,
  ⟨⟨5,5,2,by decide⟩,2355424518469747725⟩,
  ⟨⟨3,7,2,by decide⟩,-1673365760641965390⟩,
  ⟨⟨1,1,3,by decide⟩,-27770448069311483289600⟩,
  ⟨⟨3,1,3,by decide⟩,191060264255411865600⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 13 I = true := by decide +kernel
theorem rightCover : covered 13 J = true := by decide +kernel
theorem weightCert : WeightCertificate 13 13 1 1 (1) (13/12) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 13 13 1 1 (1) (13/12) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 13) (centeredLabels 13) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 13 13 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO094

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO094.certified
