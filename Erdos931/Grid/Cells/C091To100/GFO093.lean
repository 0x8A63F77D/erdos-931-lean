module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO093
open Finset
noncomputable section

def I : Axis := ⟨[⟨-12,1961990553600⟩,⟨-10,-163499212800⟩,⟨-8,29727129600⟩,⟨-6,-8918138880⟩,⟨-4,3963617280⟩,⟨-2,-2477260800⟩,⟨0,2123366400⟩,⟨2,-2477260800⟩,⟨4,3963617280⟩,⟨6,-8918138880⟩,⟨8,29727129600⟩,⟨10,-163499212800⟩,⟨12,1961990553600⟩],12,1961990553600⟩
def J : Axis := ⟨[⟨-11,-81749606400⟩,⟨-9,7431782400⟩,⟨-7,-1486356480⟩,⟨-5,495452160⟩,⟨-3,-247726080⟩,⟨-1,176947200⟩,⟨1,-176947200⟩,⟨3,247726080⟩,⟨5,-495452160⟩,⟨7,1486356480⟩,⟨9,-7431782400⟩,⟨11,81749606400⟩],11,81749606400⟩
def base : ℕ := 2^226
def top : Term 3 := ⟨⟨1,8,2,by decide⟩,1871362682546885665137⟩
def terms : List (Term 3) := [
  ⟨⟨1,0,0,by decide⟩,-10386576921982427317133786419200⟩,
  ⟨⟨3,0,0,by decide⟩,-359050456819059152917752463104⟩,
  ⟨⟨5,0,0,by decide⟩,-4286733885142120007822274048⟩,
  ⟨⟨7,0,0,by decide⟩,-8723861836200677263878144⟩,
  ⟨⟨1,2,0,by decide⟩,366598189904470428811303968768⟩,
  ⟨⟨3,2,0,by decide⟩,8636376464780553375130142208⟩,
  ⟨⟨5,2,0,by decide⟩,41354728855265661861312000⟩,
  ⟨⟨1,4,0,by decide⟩,-4335421234451530751253614592⟩,
  ⟨⟨3,4,0,by decide⟩,-47831475939186442130065152⟩,
  ⟨⟨1,6,0,by decide⟩,16681944812420499823411200⟩,
  ⟨⟨1,1,1,by decide⟩,525615333104000464480014336⟩,
  ⟨⟨3,1,1,by decide⟩,102289312575947920235469440⟩,
  ⟨⟨5,1,1,by decide⟩,-5782903395869146344146048⟩,
  ⟨⟨7,1,1,by decide⟩,283740725904993408685920⟩,
  ⟨⟨1,3,1,by decide⟩,-157230295861288760499013632⟩,
  ⟨⟨3,3,1,by decide⟩,-9214656697848923506115840⟩,
  ⟨⟨5,3,1,by decide⟩,-573019419580726441313536⟩,
  ⟨⟨1,5,1,by decide⟩,8483039128009631276163072⟩,
  ⟨⟨3,5,1,by decide⟩,340394416270870093292160⟩,
  ⟨⟨1,7,1,by decide⟩,-57557895242908576868352⟩,
  ⟨⟨1,0,2,by decide⟩,66391036421824218352853824065⟩,
  ⟨⟨3,0,2,by decide⟩,-2828143539623323229975217540⟩,
  ⟨⟨5,0,2,by decide⟩,46455491665528008443348760⟩,
  ⟨⟨7,0,2,by decide⟩,-338409331094050097217336⟩,
  ⟨⟨9,0,2,by decide⟩,902615350153903220835⟩,
  ⟨⟨1,2,2,by decide⟩,3172257453847492671235221004⟩,
  ⟨⟨3,2,2,by decide⟩,-112047045286012026356407332⟩,
  ⟨⟨5,2,2,by decide⟩,1255951624230508874196528⟩,
  ⟨⟨7,2,2,by decide⟩,-4405702055720393924496⟩,
  ⟨⟨1,4,2,by decide⟩,70851144992665405412806294⟩,
  ⟨⟨3,4,2,by decide⟩,-1581293182947937027430316⟩,
  ⟨⟨5,4,2,by decide⟩,7974920743525963851624⟩,
  ⟨⟨1,6,2,by decide⟩,669499035750096961042348⟩,
  ⟨⟨3,6,2,by decide⟩,-6343196720506358813100⟩,
  ⟨⟨1,1,3,by decide⟩,-813447497834046951321600⟩,
  ⟨⟨3,1,3,by decide⟩,5604656331457761177600⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 13 I = true := by decide +kernel
theorem rightCover : covered 12 J = true := by decide +kernel
theorem weightCert : WeightCertificate 13 12 1 1 (1) (13/11) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 13 12 1 1 (1) (13/11) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 13) (centeredLabels 12) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 13 12 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO093

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO093.certified
