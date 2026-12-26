module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO051
open Finset
noncomputable section

def I : Axis := ⟨[⟨-8,10321920⟩,⟨-6,-1290240⟩,⟨-4,368640⟩,⟨-2,-184320⟩,⟨0,147456⟩,⟨2,-184320⟩,⟨4,368640⟩,⟨6,-1290240⟩,⟨8,10321920⟩],8,10321920⟩
def J : Axis := ⟨[⟨-7,-645120⟩,⟨-5,92160⟩,⟨-3,-30720⟩,⟨-1,18432⟩,⟨1,-18432⟩,⟨3,30720⟩,⟨5,-92160⟩,⟨7,645120⟩],7,645120⟩
def base : ℕ := 2^129
def top : Term 3 := ⟨⟨0,5,2,by decide⟩,24636461126760⟩
def terms : List (Term 3) := [
  ⟨⟨0,1,0,by decide⟩,79843645540270080⟩,
  ⟨⟨2,1,0,by decide⟩,890925193065600⟩,
  ⟨⟨0,3,0,by decide⟩,-1689664912302080⟩,
  ⟨⟨0,0,1,by decide⟩,-866850975996896736⟩,
  ⟨⟨2,0,1,by decide⟩,-72670018333206240⟩,
  ⟨⟨4,0,1,by decide⟩,-356300893175436⟩,
  ⟨⟨0,2,1,by decide⟩,50008375154307264⟩,
  ⟨⟨2,2,1,by decide⟩,1399680337176000⟩,
  ⟨⟨0,4,1,by decide⟩,-637715006806752⟩,
  ⟨⟨0,1,2,by decide⟩,1519604139519336⟩,
  ⟨⟨2,1,2,by decide⟩,45190909216800⟩,
  ⟨⟨4,1,2,by decide⟩,30148907688900⟩,
  ⟨⟨0,3,2,by decide⟩,-810126621996624⟩,
  ⟨⟨2,3,2,by decide⟩,-55009232094960⟩,
  ⟨⟨0,0,3,by decide⟩,12136282205453525⟩,
  ⟨⟨2,0,3,by decide⟩,-538425119044008⟩,
  ⟨⟨4,0,3,by decide⟩,5566311408735⟩,
  ⟨⟨0,2,3,by decide⟩,869170327710750⟩,
  ⟨⟨2,2,3,by decide⟩,-17428590857160⟩,
  ⟨⟨0,4,3,by decide⟩,12086142727725⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 9 I = true := by decide +kernel
theorem rightCover : covered 8 J = true := by decide +kernel
theorem weightCert : WeightCertificate 9 8 1 1 (1) (9/7) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 9 8 1 1 (1) (9/7) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 9) (centeredLabels 8) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 9 8 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO051

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO051.certified
