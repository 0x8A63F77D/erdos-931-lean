module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO041
open Finset
noncomputable section

def I : Axis := ⟨[⟨-7,-645120⟩,⟨-5,92160⟩,⟨-3,-30720⟩,⟨-1,18432⟩,⟨1,-18432⟩,⟨3,30720⟩,⟨5,-92160⟩,⟨7,645120⟩],7,645120⟩
def J : Axis := ⟨[⟨-7,-645120⟩,⟨-5,92160⟩,⟨-3,-30720⟩,⟨-1,18432⟩,⟨1,-18432⟩,⟨3,30720⟩,⟨5,-92160⟩,⟨7,645120⟩],7,645120⟩
def base : ℕ := 2^138
def top : Term 4 := ⟨⟨0,4,2,by decide⟩,186896112516876⟩
def terms : List (Term 4) := [
  ⟨⟨0,0,0,by decide⟩,-8521537043764206⟩,
  ⟨⟨2,0,0,by decide⟩,-53461191935250⟩,
  ⟨⟨0,2,0,by decide⟩,168563525478656⟩,
  ⟨⟨1,1,1,by decide⟩,87231898160000⟩,
  ⟨⟨0,0,2,by decide⟩,21450968148900213⟩,
  ⟨⟨2,0,2,by decide⟩,22678726830386⟩,
  ⟨⟨4,0,2,by decide⟩,145619739764037⟩,
  ⟨⟨0,2,2,by decide⟩,-937261115254392⟩,
  ⟨⟨2,2,2,by decide⟩,-335895905987840⟩,
  ⟨⟨1,1,3,by decide⟩,259602490186560⟩,
  ⟨⟨3,1,3,by decide⟩,-12360764192000⟩,
  ⟨⟨1,3,3,by decide⟩,19741332759360⟩,
  ⟨⟨0,0,4,by decide⟩,-12929431105136007⟩,
  ⟨⟨2,0,4,by decide⟩,452645666534040⟩,
  ⟨⟨4,0,4,by decide⟩,-4000514860433⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 8 I = true := by decide +kernel
theorem rightCover : covered 8 J = true := by decide +kernel
theorem weightCert : WeightCertificate 8 8 2 1 (1) (8/7) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 4 2 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 4) (lead : Col 4),
    WeightCertificate 8 8 2 1 (1) (8/7) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 8) (centeredLabels 8) 2 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 8 8 2 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO041

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO041.certified
