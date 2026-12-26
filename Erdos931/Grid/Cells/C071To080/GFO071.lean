module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO071
open Finset
noncomputable section

def I : Axis := ⟨[⟨-10,3715891200⟩,⟨-8,-371589120⟩,⟨-6,82575360⟩,⟨-4,-30965760⟩,⟨-2,17694720⟩,⟨0,-14745600⟩,⟨2,17694720⟩,⟨4,-30965760⟩,⟨6,82575360⟩,⟨8,-371589120⟩,⟨10,3715891200⟩],10,3715891200⟩
def J : Axis := ⟨[⟨-10,3715891200⟩,⟨-8,-371589120⟩,⟨-6,82575360⟩,⟨-4,-30965760⟩,⟨-2,17694720⟩,⟨0,-14745600⟩,⟨2,17694720⟩,⟨4,-30965760⟩,⟨6,82575360⟩,⟨8,-371589120⟩,⟨10,3715891200⟩],10,3715891200⟩
def base : ℕ := 2^166
def top : Term 3 := ⟨⟨1,7,2,by decide⟩,169780583115⟩
def terms : List (Term 3) := [
  ⟨⟨1,1,0,by decide⟩,-95146257933952000⟩,
  ⟨⟨3,1,0,by decide⟩,-2886356672193280⟩,
  ⟨⟨5,1,0,by decide⟩,-11917917531520⟩,
  ⟨⟨1,3,0,by decide⟩,2814488640691200⟩,
  ⟨⟨3,3,0,by decide⟩,34054983334944⟩,
  ⟨⟨1,5,0,by decide⟩,-18997069212000⟩,
  ⟨⟨1,1,1,by decide⟩,3871299984131840⟩,
  ⟨⟨3,1,1,by decide⟩,-821266429940000⟩,
  ⟨⟨5,1,1,by decide⟩,106287507183000⟩,
  ⟨⟨1,3,1,by decide⟩,-337386474497600⟩,
  ⟨⟨3,3,1,by decide⟩,-149171232826000⟩,
  ⟨⟨1,5,1,by decide⟩,45684712877760⟩,
  ⟨⟨1,1,2,by decide⟩,93874169821134080⟩,
  ⟨⟨3,1,2,by decide⟩,-5608326216443280⟩,
  ⟨⟨5,1,2,by decide⟩,93544221978900⟩,
  ⟨⟨7,1,2,by decide⟩,-454934628720⟩,
  ⟨⟨1,3,2,by decide⟩,6815964626290160⟩,
  ⟨⟨3,3,2,by decide⟩,-197657451058980⟩,
  ⟨⟨5,3,2,by decide⟩,1183342220775⟩,
  ⟨⟨1,5,2,by decide⟩,98147634360776⟩,
  ⟨⟨3,5,2,by decide⟩,-898188175170⟩,
  ⟨⟨1,1,3,by decide⟩,-2599211871313920⟩,
  ⟨⟨3,1,3,by decide⟩,22882526092800⟩,
  ⟨⟨5,1,3,by decide⟩,24610893120⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 11 I = true := by decide +kernel
theorem rightCover : covered 11 J = true := by decide +kernel
theorem weightCert : WeightCertificate 11 11 1 1 (1) (11/10) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 11 11 1 1 (1) (11/10) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 11) (centeredLabels 11) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 11 11 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO071

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO071.certified
