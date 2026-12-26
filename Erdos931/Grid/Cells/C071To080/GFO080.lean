module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO080
open Finset
noncomputable section

def I : Axis := ⟨[⟨-11,-81749606400⟩,⟨-9,7431782400⟩,⟨-7,-1486356480⟩,⟨-5,495452160⟩,⟨-3,-247726080⟩,⟨-1,176947200⟩,⟨1,-176947200⟩,⟨3,247726080⟩,⟨5,-495452160⟩,⟨7,1486356480⟩,⟨9,-7431782400⟩,⟨11,81749606400⟩],11,81749606400⟩
def J : Axis := ⟨[⟨-9,-185794560⟩,⟨-7,20643840⟩,⟨-5,-5160960⟩,⟨-3,2211840⟩,⟨-1,-1474560⟩,⟨1,1474560⟩,⟨3,-2211840⟩,⟨5,5160960⟩,⟨7,-20643840⟩,⟨9,185794560⟩],9,185794560⟩
def base : ℕ := 2^229
def top : Term 3 := ⟨⟨0,7,2,by decide⟩,7268437726724405713697508454161⟩
def terms : List (Term 3) := [
  ⟨⟨0,1,0,by decide⟩,5101639227441026432566491898433041993728⟩,
  ⟨⟨2,1,0,by decide⟩,191009951734390240626476787902035627008⟩,
  ⟨⟨4,1,0,by decide⟩,1091626309009122842732119338938342400⟩,
  ⟨⟨6,1,0,by decide⟩,-1527497614511060141473901505063936⟩,
  ⟨⟨0,3,0,by decide⟩,-172566501563819831301227975838453504000⟩,
  ⟨⟨2,3,0,by decide⟩,-2715822664552401661882019921670144000⟩,
  ⟨⟨0,5,0,by decide⟩,1363905753680637592468297648342502400⟩,
  ⟨⟨1,0,1,by decide⟩,22979888428859048998717831003351851936⟩,
  ⟨⟨3,0,1,by decide⟩,-859559136818595234403213825035913728⟩,
  ⟨⟨5,0,1,by decide⟩,157034004965166194088684494088760848⟩,
  ⟨⟨7,0,1,by decide⟩,-615914986779123426012603494851056⟩,
  ⟨⟨1,2,1,by decide⟩,-1036905165208676938318629702000515424⟩,
  ⟨⟨3,2,1,by decide⟩,-222782983739468001692274120278177952⟩,
  ⟨⟨5,2,1,by decide⟩,1556574888168459773167476858638976⟩,
  ⟨⟨1,4,1,by decide⟩,74897109587072513318977403405478000⟩,
  ⟨⟨3,4,1,by decide⟩,-806013415265229275294467363086000⟩,
  ⟨⟨0,1,2,by decide⟩,-299976469010859228174117716876113995⟩,
  ⟨⟨2,1,2,by decide⟩,17827282548332187164895961085182652⟩,
  ⟨⟨4,1,2,by decide⟩,-104803441786755537723927800631406⟩,
  ⟨⟨6,1,2,by decide⟩,-844369826115477292535716159348⟩,
  ⟨⟨0,3,2,by decide⟩,-36965381656498855203144205635404331⟩,
  ⟨⟨2,3,2,by decide⟩,305258911978098865597042408488180⟩,
  ⟨⟨4,3,2,by decide⟩,7135841978502936721025306112810⟩,
  ⟨⟨0,5,2,by decide⟩,-322365335692523479756665991468743⟩,
  ⟨⟨2,5,2,by decide⟩,-13360348294061540407385711531724⟩,
  ⟨⟨1,0,3,by decide⟩,-1168848586497798351312557767831818⟩,
  ⟨⟨3,0,3,by decide⟩,23361389527762548415845742818348⟩,
  ⟨⟨5,0,3,by decide⟩,-113097564151422978797297453826⟩,
  ⟨⟨1,2,3,by decide⟩,-16747266056559911498338180540072⟩,
  ⟨⟨3,2,3,by decide⟩,133221311854728798568284271624⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 12 I = true := by decide +kernel
theorem rightCover : covered 10 J = true := by decide +kernel
theorem weightCert : WeightCertificate 12 10 1 1 (11/10) (4/3) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 12 10 1 1 (11/10) (4/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 12) (centeredLabels 10) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 12 10 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO080

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO080.certified
