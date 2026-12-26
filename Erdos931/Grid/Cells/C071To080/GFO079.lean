module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO079
open Finset
noncomputable section

def I : Axis := ⟨[⟨-11,-81749606400⟩,⟨-9,7431782400⟩,⟨-7,-1486356480⟩,⟨-5,495452160⟩,⟨-3,-247726080⟩,⟨-1,176947200⟩,⟨1,-176947200⟩,⟨3,247726080⟩,⟨5,-495452160⟩,⟨7,1486356480⟩,⟨9,-7431782400⟩,⟨11,81749606400⟩],11,81749606400⟩
def J : Axis := ⟨[⟨-8,10321920⟩,⟨-6,-1290240⟩,⟨-4,368640⟩,⟨-2,-184320⟩,⟨0,147456⟩,⟨2,-184320⟩,⟨4,368640⟩,⟨6,-1290240⟩,⟨8,10321920⟩],8,10321920⟩
def base : ℕ := 2^239
def top : Term 3 := ⟨⟨0,6,2,by decide⟩,3687688898728025934281328946883727000⟩
def terms : List (Term 3) := [
  ⟨⟨0,0,0,by decide⟩,65836546414309034903332473688405910798917632000⟩,
  ⟨⟨2,0,0,by decide⟩,3243956006450102495564212689265759012552704000⟩,
  ⟨⟨4,0,0,by decide⟩,75383807303558388401925757355176184733696000⟩,
  ⟨⟨6,0,0,by decide⟩,240653468837074844051845848935629406208000⟩,
  ⟨⟨0,2,0,by decide⟩,-2955626357541449745107541581133198191605186560⟩,
  ⟨⟨2,2,0,by decide⟩,-65357573915489871939816419951709365965946880⟩,
  ⟨⟨4,2,0,by decide⟩,-717494672015276691754375109652126414274560⟩,
  ⟨⟨0,4,0,by decide⟩,30633334929997195041912786671671836180480000⟩,
  ⟨⟨1,0,1,by decide⟩,4502285517068026056366021731394340746365952⟩,
  ⟨⟨3,0,1,by decide⟩,256991789384670452545580978279443462161408⟩,
  ⟨⟨5,0,1,by decide⟩,6358258447639768656479704825535326000128⟩,
  ⟨⟨7,0,1,by decide⟩,512761782715095021833484105503380134912⟩,
  ⟨⟨1,2,1,by decide⟩,-354356325823912060171223488507410251589120⟩,
  ⟨⟨3,2,1,by decide⟩,-49860711723561780111889673431903693685760⟩,
  ⟨⟨5,2,1,by decide⟩,-376751996377392597512957262374807877120⟩,
  ⟨⟨1,4,1,by decide⟩,23666662329902181979061948547561983232000⟩,
  ⟨⟨0,0,2,by decide⟩,-49604860672256933397263217836786119162704⟩,
  ⟨⟨2,0,2,by decide⟩,1659251001006998832455056594408010275440⟩,
  ⟨⟨4,0,2,by decide⟩,-11666355115956004866544103184806484720⟩,
  ⟨⟨6,0,2,by decide⟩,-39809038461046619353169815247373360⟩,
  ⟨⟨0,2,2,by decide⟩,-3306691278296584197662669173933423417065⟩,
  ⟨⟨2,2,2,by decide⟩,28543227457483847690954938051160387850⟩,
  ⟨⟨4,2,2,by decide⟩,1538965540147762798550534602611402975⟩,
  ⟨⟨0,4,2,by decide⟩,-120029322831174746202811761485561478096⟩,
  ⟨⟨2,4,2,by decide⟩,-4722058221581829587322118021292235600⟩,
  ⟨⟨1,0,3,by decide⟩,-3315173917890364779842532021820940020⟩,
  ⟨⟨3,0,3,by decide⟩,62111697989813561842030108728863560⟩,
  ⟨⟨5,0,3,by decide⟩,-286109654075583173502345932553300⟩,
  ⟨⟨1,2,3,by decide⟩,-47858121937643796373780411342212096⟩,
  ⟨⟨3,2,3,by decide⟩,357202271335571411802021178602624⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 12 I = true := by decide +kernel
theorem rightCover : covered 9 J = true := by decide +kernel
theorem weightCert : WeightCertificate 12 9 1 1 (11/9) (3/2) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 12 9 1 1 (11/9) (3/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 12) (centeredLabels 9) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 12 9 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO079

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO079.certified
