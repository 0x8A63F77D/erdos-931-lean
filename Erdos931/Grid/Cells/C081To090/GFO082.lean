module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO082
open Finset
noncomputable section

def I : Axis := ⟨[⟨-11,-81749606400⟩,⟨-9,7431782400⟩,⟨-7,-1486356480⟩,⟨-5,495452160⟩,⟨-3,-247726080⟩,⟨-1,176947200⟩,⟨1,-176947200⟩,⟨3,247726080⟩,⟨5,-495452160⟩,⟨7,1486356480⟩,⟨9,-7431782400⟩,⟨11,81749606400⟩],11,81749606400⟩
def J : Axis := ⟨[⟨-11,-81749606400⟩,⟨-9,7431782400⟩,⟨-7,-1486356480⟩,⟨-5,495452160⟩,⟨-3,-247726080⟩,⟨-1,176947200⟩,⟨1,-176947200⟩,⟨3,247726080⟩,⟨5,-495452160⟩,⟨7,1486356480⟩,⟨9,-7431782400⟩,⟨11,81749606400⟩],11,81749606400⟩
def base : ℕ := 2^251
def top : Term 4 := ⟨⟨0,8,2,by decide⟩,9245980754277270948945⟩
def terms : List (Term 4) := [
  ⟨⟨0,0,0,by decide⟩,-172708081302442841189006832288⟩,
  ⟨⟨2,0,0,by decide⟩,-5915972017733531937560776256⟩,
  ⟨⟨4,0,0,by decide⟩,-70400910812466678310272224⟩,
  ⟨⟨6,0,0,by decide⟩,-162320914094328813055232⟩,
  ⟨⟨0,2,0,by decide⟩,5414689253469145790142905760⟩,
  ⟨⟨2,2,0,by decide⟩,127894198006895494271423040⟩,
  ⟨⟨4,2,0,by decide⟩,657317008792761759842400⟩,
  ⟨⟨0,4,0,by decide⟩,-57256215507798388590104640⟩,
  ⟨⟨2,4,0,by decide⟩,-661026823727677098024960⟩,
  ⟨⟨0,6,0,by decide⟩,200910615553250462059200⟩,
  ⟨⟨1,1,1,by decide⟩,-43051149841557069680262080⟩,
  ⟨⟨3,1,1,by decide⟩,7487080557892702673978240⟩,
  ⟨⟨5,1,1,by decide⟩,-452341058756859261063360⟩,
  ⟨⟨1,3,1,by decide⟩,-2473461750564992291991040⟩,
  ⟨⟨3,3,1,by decide⟩,-171408818155222067087360⟩,
  ⟨⟨1,5,1,by decide⟩,194275474158608063020800⟩,
  ⟨⟨0,0,2,by decide⟩,172708081302442841189006832288⟩,
  ⟨⟨2,0,2,by decide⟩,-8456248577913658595472206808⟩,
  ⟨⟨4,0,2,by decide⟩,163721639631196737635700870⟩,
  ⟨⟨6,0,2,by decide⟩,-1440637618834060688038140⟩,
  ⟨⟨8,0,2,by decide⟩,4585617364124552010255⟩,
  ⟨⟨0,2,2,by decide⟩,8972284560243985288882071784⟩,
  ⟨⟨2,2,2,by decide⟩,-379634173952107614865508484⟩,
  ⟨⟨4,2,2,by decide⟩,5645401581345775876935000⟩,
  ⟨⟨6,2,2,by decide⟩,-22774651509499728798960⟩,
  ⟨⟨0,4,2,by decide⟩,210546944154157469457751438⟩,
  ⟨⟨2,4,2,by decide⟩,-7918474362924862596928068⟩,
  ⟨⟨4,4,2,by decide⟩,41099280037476725364300⟩,
  ⟨⟨0,6,2,by decide⟩,4108304512783377486013720⟩,
  ⟨⟨2,6,2,by decide⟩,-32149068016193683895340⟩,
  ⟨⟨1,1,3,by decide⟩,28297931775616523688267600⟩,
  ⟨⟨3,1,3,by decide⟩,-159562212546339572785200⟩,
  ⟨⟨5,1,3,by decide⟩,403859236876326000⟩,
  ⟨⟨7,1,3,by decide⟩,-7158630185135629200⟩,
  ⟨⟨1,3,3,by decide⟩,274461885341609591808000⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 12 I = true := by decide +kernel
theorem rightCover : covered 12 J = true := by decide +kernel
theorem weightCert : WeightCertificate 12 12 2 1 (1) (12/11) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 4 2 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 4) (lead : Col 4),
    WeightCertificate 12 12 2 1 (1) (12/11) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 12) (centeredLabels 12) 2 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 12 12 2 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO082

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO082.certified
