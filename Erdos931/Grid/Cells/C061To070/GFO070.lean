module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO070
open Finset
noncomputable section

def I : Axis := ⟨[⟨-10,3715891200⟩,⟨-8,-371589120⟩,⟨-6,82575360⟩,⟨-4,-30965760⟩,⟨-2,17694720⟩,⟨0,-14745600⟩,⟨2,17694720⟩,⟨4,-30965760⟩,⟨6,82575360⟩,⟨8,-371589120⟩,⟨10,3715891200⟩],10,3715891200⟩
def J : Axis := ⟨[⟨-9,-185794560⟩,⟨-7,20643840⟩,⟨-5,-5160960⟩,⟨-3,2211840⟩,⟨-1,-1474560⟩,⟨1,1474560⟩,⟨3,-2211840⟩,⟨5,5160960⟩,⟨7,-20643840⟩,⟨9,185794560⟩],9,185794560⟩
def base : ℕ := 2^179
def top : Term 3 := ⟨⟨1,6,2,by decide⟩,342988768223208107⟩
def terms : List (Term 3) := [
  ⟨⟨1,0,0,by decide⟩,2150950979834863186780800⟩,
  ⟨⟨3,0,0,by decide⟩,70166294690000543274240⟩,
  ⟨⟨5,0,0,by decide⟩,-622308676908387845376⟩,
  ⟨⟨1,2,0,by decide⟩,74037396662770583750400⟩,
  ⟨⟨3,2,0,by decide⟩,796518343868208369408⟩,
  ⟨⟨1,4,0,by decide⟩,-1471271814544880880000⟩,
  ⟨⟨1,1,1,by decide⟩,63758959542337921548016⟩,
  ⟨⟨3,1,1,by decide⟩,-4529436300649267219168⟩,
  ⟨⟨5,1,1,by decide⟩,1092359705071486730736⟩,
  ⟨⟨1,3,1,by decide⟩,-3830713909183186557280⟩,
  ⟨⟨3,3,1,by decide⟩,-1134466731376946172128⟩,
  ⟨⟨1,5,1,by decide⟩,272136704872976287344⟩,
  ⟨⟨1,0,2,by decide⟩,-19525109102161697260611⟩,
  ⟨⟨3,0,2,by decide⟩,1202763773682159413186⟩,
  ⟨⟨5,0,2,by decide⟩,-28889156348113298314⟩,
  ⟨⟨7,0,2,by decide⟩,36419968516086155⟩,
  ⟨⟨1,2,2,by decide⟩,-1367948419477335222735⟩,
  ⟨⟨3,2,2,by decide⟩,276447480237919706100⟩,
  ⟨⟨5,2,2,by decide⟩,131182124297834610⟩,
  ⟨⟨1,4,2,by decide⟩,-477889441189542309785⟩,
  ⟨⟨3,4,2,by decide⟩,-531970354405313670⟩,
  ⟨⟨1,1,3,by decide⟩,-510482350431708520320⟩,
  ⟨⟨3,1,3,by decide⟩,3495807816201691144⟩,
  ⟨⟨5,1,3,by decide⟩,21379493368184798⟩,
  ⟨⟨1,3,3,by decide⟩,-5064765671514861312⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 11 I = true := by decide +kernel
theorem rightCover : covered 10 J = true := by decide +kernel
theorem weightCert : WeightCertificate 11 10 1 1 (1) (11/9) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 11 10 1 1 (1) (11/9) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 11) (centeredLabels 10) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 11 10 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO070

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO070.certified
