module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO024
open Finset
noncomputable section

def I : Axis := ⟨[⟨-5,-3840⟩,⟨-3,768⟩,⟨-1,-384⟩,⟨1,384⟩,⟨3,-768⟩,⟨5,3840⟩],5,3840⟩
def J : Axis := ⟨[⟨-5,-3840⟩,⟨-3,768⟩,⟨-1,-384⟩,⟨1,384⟩,⟨3,-768⟩,⟨5,3840⟩],5,3840⟩
def base : ℕ := 2^188
def top : Term 6 := ⟨⟨5,1,3,by decide⟩,678311111840823585469148224680⟩
def terms : List (Term 6) := [
  ⟨⟨0,0,0,by decide⟩,165669240537480542355945200000⟩,
  ⟨⟨2,0,0,by decide⟩,-1089376178377175114333637632000⟩,
  ⟨⟨0,2,0,by decide⟩,41554949930899317153080000000⟩,
  ⟨⟨1,1,1,by decide⟩,1774338282341072359523878140000⟩,
  ⟨⟨3,1,1,by decide⟩,-383497610323374928443698143200⟩,
  ⟨⟨0,0,2,by decide⟩,176299231706830967044671468213750⟩,
  ⟨⟨2,0,2,by decide⟩,14956368353648149036008225804300⟩,
  ⟨⟨4,0,2,by decide⟩,-4504382509454535053697376344018⟩,
  ⟨⟨0,2,2,by decide⟩,-19720386167955781381834686681000⟩,
  ⟨⟨2,2,2,by decide⟩,3274236190136869793935660156680⟩,
  ⟨⟨0,4,2,by decide⟩,128813065120612248493320450000⟩,
  ⟨⟨1,1,3,by decide⟩,24151847548878182314932993811800⟩,
  ⟨⟨3,1,3,by decide⟩,-11831095634316016568217009540336⟩,
  ⟨⟨1,3,3,by decide⟩,2230942558705033973862641160240⟩,
  ⟨⟨0,0,4,by decide⟩,-375005644322242480693995420718125⟩,
  ⟨⟨2,0,4,by decide⟩,-15152248577279481323621620801125⟩,
  ⟨⟨4,0,4,by decide⟩,10808032041195474700181166836250⟩,
  ⟨⟨6,0,4,by decide⟩,-470062889911650252890264164650⟩,
  ⟨⟨0,2,4,by decide⟩,-2926122141481240536176923819350⟩,
  ⟨⟨2,2,4,by decide⟩,1253317975659948399980088495726⟩,
  ⟨⟨4,2,4,by decide⟩,522082779799377816486028080540⟩,
  ⟨⟨0,4,4,by decide⟩,6225929463829374146400889482405⟩,
  ⟨⟨2,4,4,by decide⟩,-1226264050618878576499493772375⟩,
  ⟨⟨1,1,5,by decide⟩,30614593610865178603073897612100⟩,
  ⟨⟨3,1,5,by decide⟩,2074490952985523839141274125500⟩,
  ⟨⟨5,1,5,by decide⟩,-47379982056256816536958617600⟩,
  ⟨⟨1,3,5,by decide⟩,-10342267943951605410492275652372⟩,
  ⟨⟨3,3,5,by decide⟩,-225749599067695626591438326220⟩,
  ⟨⟨1,5,5,by decide⟩,781441662059055756773608860000⟩,
  ⟨⟨0,0,6,by decide⟩,198540743374874033106968007304375⟩,
  ⟨⟨2,0,6,by decide⟩,-26985133319033709236818352153125⟩,
  ⟨⟨4,0,6,by decide⟩,1065481450412694858855318973125⟩,
  ⟨⟨6,0,6,by decide⟩,-12379032044775886210630284375⟩,
  ⟨⟨0,2,6,by decide⟩,-5665436361536094037906854281600⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 6 I = true := by decide +kernel
theorem rightCover : covered 6 J = true := by decide +kernel
theorem weightCert : WeightCertificate 6 6 2 2 (1) (6/5) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 6 2 2).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 6) (lead : Col 6),
    WeightCertificate 6 6 2 2 (1) (6/5) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 6) 2 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 6 2 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO024

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO024.certified
