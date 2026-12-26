module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO069
open Finset
noncomputable section

def I : Axis := ⟨[⟨-10,3715891200⟩,⟨-8,-371589120⟩,⟨-6,82575360⟩,⟨-4,-30965760⟩,⟨-2,17694720⟩,⟨0,-14745600⟩,⟨2,17694720⟩,⟨4,-30965760⟩,⟨6,82575360⟩,⟨8,-371589120⟩,⟨10,3715891200⟩],10,3715891200⟩
def J : Axis := ⟨[⟨-8,10321920⟩,⟨-6,-1290240⟩,⟨-4,368640⟩,⟨-2,-184320⟩,⟨0,147456⟩,⟨2,-184320⟩,⟨4,368640⟩,⟨6,-1290240⟩,⟨8,10321920⟩],8,10321920⟩
def base : ℕ := 2^202
def top : Term 3 := ⟨⟨0,6,2,by decide⟩,6681737632212866944381379103⟩
def terms : List (Term 3) := [
  ⟨⟨0,0,0,by decide⟩,2125794522182192076918946560335872000⟩,
  ⟨⟨2,0,0,by decide⟩,100307330518013807293040579327523840⟩,
  ⟨⟨4,0,0,by decide⟩,854734874315688525748670079398400⟩,
  ⟨⟨6,0,0,by decide⟩,-1903830785759530315050293170240⟩,
  ⟨⟨0,2,0,by decide⟩,-82959135987967050193767703535616000⟩,
  ⟨⟨2,2,0,by decide⟩,-1789072346706849040099913462292480⟩,
  ⟨⟨0,4,0,by decide⟩,784276659941258403294222855168000⟩,
  ⟨⟨0,0,1,by decide⟩,-2632077199503669271875781787105280⟩,
  ⟨⟨2,0,1,by decide⟩,126937488508929742738724422842720⟩,
  ⟨⟨4,0,1,by decide⟩,-36885354337737957360800412533040⟩,
  ⟨⟨6,0,1,by decide⟩,1170860427019666327367393028630⟩,
  ⟨⟨0,2,1,by decide⟩,27140539750433904067849347609600⟩,
  ⟨⟨2,2,1,by decide⟩,-6585150884441688328131299355264⟩,
  ⟨⟨4,2,1,by decide⟩,-685630260350746709573357598816⟩,
  ⟨⟨0,4,1,by decide⟩,4102154620715815064335480654080⟩,
  ⟨⟨0,0,2,by decide⟩,-215104342970375215660524219555840⟩,
  ⟨⟨2,0,2,by decide⟩,9639245388303758076329108058144⟩,
  ⟨⟨4,0,2,by decide⟩,-123116858672191233076674588240⟩,
  ⟨⟨6,0,2,by decide⟩,-67058673509514650387357934⟩,
  ⟨⟨0,2,2,by decide⟩,-12722130147885335198333694792288⟩,
  ⟨⟨2,2,2,by decide⟩,543040868849584590551935529100⟩,
  ⟨⟨4,2,2,by decide⟩,5130417521722505181764441715⟩,
  ⟨⟨0,4,2,by decide⟩,-902780360586496421429872806180⟩,
  ⟨⟨2,4,2,by decide⟩,-11512915719265450416214792350⟩,
  ⟨⟨0,0,3,by decide⟩,237958812428806847501282543488⟩,
  ⟨⟨2,0,3,by decide⟩,-9601740906609945526240145184⟩,
  ⟨⟨4,0,3,by decide⟩,74273720351770269059155272⟩,
  ⟨⟨0,2,3,by decide⟩,28204636412107739949662574090⟩,
  ⟨⟨2,2,3,by decide⟩,-376873827835071505951768140⟩,
  ⟨⟨0,4,3,by decide⟩,315945945663755589666792594⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 11 I = true := by decide +kernel
theorem rightCover : covered 9 J = true := by decide +kernel
theorem weightCert : WeightCertificate 11 9 1 1 (10/9) (11/8) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 11 9 1 1 (10/9) (11/8) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 11) (centeredLabels 9) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 11 9 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO069

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO069.certified
