module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO060
open Finset
noncomputable section

def I : Axis := ⟨[⟨-9,-185794560⟩,⟨-7,20643840⟩,⟨-5,-5160960⟩,⟨-3,2211840⟩,⟨-1,-1474560⟩,⟨1,1474560⟩,⟨3,-2211840⟩,⟨5,5160960⟩,⟨7,-20643840⟩,⟨9,185794560⟩],9,185794560⟩
def J : Axis := ⟨[⟨-8,10321920⟩,⟨-6,-1290240⟩,⟨-4,368640⟩,⟨-2,-184320⟩,⟨0,147456⟩,⟨2,-184320⟩,⟨4,368640⟩,⟨6,-1290240⟩,⟨8,10321920⟩],8,10321920⟩
def base : ℕ := 2^142
def top : Term 3 := ⟨⟨1,5,2,by decide⟩,2572793355825⟩
def terms : List (Term 3) := [
  ⟨⟨1,1,0,by decide⟩,12566986473000960⟩,
  ⟨⟨3,1,0,by decide⟩,111031019939840⟩,
  ⟨⟨1,3,0,by decide⟩,-215604990881280⟩,
  ⟨⟨0,1,1,by decide⟩,-122292150392214180⟩,
  ⟨⟨2,1,1,by decide⟩,-6820686030129400⟩,
  ⟨⟨4,1,1,by decide⟩,-16002334905700⟩,
  ⟨⟨0,3,1,by decide⟩,5261500206977616⟩,
  ⟨⟨2,3,1,by decide⟩,96412846209680⟩,
  ⟨⟨0,5,1,by decide⟩,-50651316371880⟩,
  ⟨⟨1,1,2,by decide⟩,112215703623125⟩,
  ⟨⟨3,1,2,by decide⟩,-53783720209450⟩,
  ⟨⟨5,1,2,by decide⟩,3237309480405⟩,
  ⟨⟨1,3,2,by decide⟩,-22177968001060⟩,
  ⟨⟨3,3,2,by decide⟩,-5819198024640⟩,
  ⟨⟨0,1,3,by decide⟩,1336279624583904⟩,
  ⟨⟨2,1,3,by decide⟩,-64477890631840⟩,
  ⟨⟨4,1,3,by decide⟩,641706838080⟩,
  ⟨⟨0,3,3,by decide⟩,107821390792115⟩,
  ⟨⟨2,3,3,by decide⟩,-1979762960175⟩,
  ⟨⟨0,5,3,by decide⟩,1347151310505⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 10 I = true := by decide +kernel
theorem rightCover : covered 9 J = true := by decide +kernel
theorem weightCert : WeightCertificate 10 9 1 1 (1) (5/4) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 10 9 1 1 (1) (5/4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 10) (centeredLabels 9) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 10 9 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO060

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO060.certified
