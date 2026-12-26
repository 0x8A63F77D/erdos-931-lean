module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO042
open Finset
noncomputable section

def I : Axis := ⟨[⟨-8,10321920⟩,⟨-6,-1290240⟩,⟨-4,368640⟩,⟨-2,-184320⟩,⟨0,147456⟩,⟨2,-184320⟩,⟨4,368640⟩,⟨6,-1290240⟩,⟨8,10321920⟩],8,10321920⟩
def J : Axis := ⟨[⟨-2,8⟩,⟨0,-4⟩,⟨2,8⟩],2,8⟩
def base : ℕ := 2^193
def top : Term 6 := ⟨⟨8,0,2,by decide⟩,123349623598140071531755562680320⟩
def terms : List (Term 6) := [
  ⟨⟨0,0,0,by decide⟩,17338307692185162595202759640628134430340284416⟩,
  ⟨⟨2,0,0,by decide⟩,-12205050031185591231927734013360127618024734720⟩,
  ⟨⟨4,0,0,by decide⟩,5041746750678636292904120007789055078953910272⟩,
  ⟨⟨6,0,0,by decide⟩,-503999702002585255777878406486185186856796160⟩,
  ⟨⟨8,0,0,by decide⟩,17631367409314387844093010891385503699959808⟩,
  ⟨⟨10,0,0,by decide⟩,-129818811005729539955712349100081015685120⟩,
  ⟨⟨12,0,0,by decide⟩,-2215037656141360959118246068748598378496⟩,
  ⟨⟨0,2,0,by decide⟩,-15333267829100400247328258613259105342586880000⟩,
  ⟨⟨2,2,0,by decide⟩,-239195830265046426854691650757640333138329600⟩,
  ⟨⟨4,2,0,by decide⟩,-169903979277674091479519897462303574982656000⟩,
  ⟨⟨6,2,0,by decide⟩,8014865774777417131416641262556404095385600⟩,
  ⟨⟨0,4,0,by decide⟩,2659098619417420371806368550491487050137600000⟩,
  ⟨⟨0,0,1,by decide⟩,1022172557941456489427405097418692231168000⟩,
  ⟨⟨2,0,1,by decide⟩,-996013267678841328501760427831564068454400⟩,
  ⟨⟨4,0,1,by decide⟩,175941199050884078825803847299258908672000⟩,
  ⟨⟨6,0,1,by decide⟩,-11710545092401621988825309042983305216000⟩,
  ⟨⟨8,0,1,by decide⟩,332555435120591076532488971728453632000⟩,
  ⟨⟨10,0,1,by decide⟩,-3410313736396600802951594924153241600⟩,
  ⟨⟨0,2,1,by decide⟩,-209757775558773364574988686231070572544000⟩,
  ⟨⟨2,2,1,by decide⟩,53310013528896528492724629990212527718400⟩,
  ⟨⟨4,2,1,by decide⟩,-949800852861333616533059330258239488000⟩,
  ⟨⟨0,0,2,by decide⟩,17383530626851289900328386579008585728⟩,
  ⟨⟨2,0,2,by decide⟩,-4021959924973599642981642794434560000⟩,
  ⟨⟨4,0,2,by decide⟩,301399812262272618682422529913782272⟩,
  ⟨⟨6,0,2,by decide⟩,-9800883593480577458372270140293120⟩,
  ⟨⟨0,2,2,by decide⟩,-6102531948618394566984819265241088000⟩,
  ⟨⟨2,2,2,by decide⟩,90586998496408265012705458205491200⟩,
  ⟨⟨0,0,3,by decide⟩,70912001754544433324870484099072⟩,
  ⟨⟨2,0,3,by decide⟩,-8321140687540497266631834132480⟩,
  ⟨⟨4,0,3,by decide⟩,170152879558585194649782024192⟩,
  ⟨⟨0,0,4,by decide⟩,145413216630590604727629312⟩,
  ⟨⟨2,0,4,by decide⟩,-4512932099215947422730000⟩,
  ⟨⟨0,0,5,by decide⟩,-51917023905148026053⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 9 I = true := by decide +kernel
theorem rightCover : covered 3 J = true := by decide +kernel
theorem weightCert : WeightCertificate 9 3 2 2 (8/3) (3) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 6 2 2).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 6) (lead : Col 6),
    WeightCertificate 9 3 2 2 (8/3) (3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 9) (centeredLabels 3) 2 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 9 3 2 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO042

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO042.certified
