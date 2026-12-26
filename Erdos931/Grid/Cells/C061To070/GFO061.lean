module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO061
open Finset
noncomputable section

def I : Axis := ⟨[⟨-9,-185794560⟩,⟨-7,20643840⟩,⟨-5,-5160960⟩,⟨-3,2211840⟩,⟨-1,-1474560⟩,⟨1,1474560⟩,⟨3,-2211840⟩,⟨5,5160960⟩,⟨7,-20643840⟩,⟨9,185794560⟩],9,185794560⟩
def J : Axis := ⟨[⟨-9,-185794560⟩,⟨-7,20643840⟩,⟨-5,-5160960⟩,⟨-3,2211840⟩,⟨-1,-1474560⟩,⟨1,1474560⟩,⟨3,-2211840⟩,⟨5,5160960⟩,⟨7,-20643840⟩,⟨9,185794560⟩],9,185794560⟩
def base : ℕ := 2^188
def top : Term 4 := ⟨⟨0,6,2,by decide⟩,35296192249616529⟩
def terms : List (Term 4) := [
  ⟨⟨0,0,0,by decide⟩,896190880984244553708⟩,
  ⟨⟨2,0,0,by decide⟩,38898614187484163112⟩,
  ⟨⟨4,0,0,by decide⟩,218483724717830572⟩,
  ⟨⟨0,2,0,by decide⟩,-29171151645377753088⟩,
  ⟨⟨2,2,0,by decide⟩,-535020349501013376⟩,
  ⟨⟨0,4,0,by decide⟩,224915883239259072⟩,
  ⟨⟨1,1,1,by decide⟩,-5445797796015967104⟩,
  ⟨⟨3,1,1,by decide⟩,1651597605875830272⟩,
  ⟨⟨1,3,1,by decide⟩,-683748559614384768⟩,
  ⟨⟨0,0,2,by decide⟩,-896190880984244553708⟩,
  ⟨⟨2,0,2,by decide⟩,50556666382095792996⟩,
  ⟨⟨4,0,2,by decide⟩,-763651064113625457⟩,
  ⟨⟨6,0,2,by decide⟩,-3831189749455068⟩,
  ⟨⟨0,2,2,by decide⟩,-55630713275839470516⟩,
  ⟨⟨2,2,2,by decide⟩,2809023856543134426⟩,
  ⟨⟨4,2,2,by decide⟩,55367312002767765⟩,
  ⟨⟨0,4,2,by decide⟩,-3335539623617421957⟩,
  ⟨⟨2,4,2,by decide⟩,-85257471539899890⟩,
  ⟨⟨1,1,3,by decide⟩,792382147653234600⟩,
  ⟨⟨3,1,3,by decide⟩,-364069631271068352⟩,
  ⟨⟨5,1,3,by decide⟩,4885646976435456⟩,
  ⟨⟨1,3,3,by decide⟩,778008157741459568⟩,
  ⟨⟨3,3,3,by decide⟩,-15093240873480000⟩,
  ⟨⟨1,5,3,by decide⟩,8632750934015208⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 10 I = true := by decide +kernel
theorem rightCover : covered 10 J = true := by decide +kernel
theorem weightCert : WeightCertificate 10 10 2 1 (1) (10/9) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 4 2 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 4) (lead : Col 4),
    WeightCertificate 10 10 2 1 (1) (10/9) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 10) (centeredLabels 10) 2 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 10 10 2 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO061

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO061.certified
