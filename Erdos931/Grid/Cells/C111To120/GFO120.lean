module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO120
open Finset
noncomputable section

def I : Axis := ⟨[⟨-14,1428329123020800⟩,⟨-12,-102023508787200⟩,⟨-10,15695924428800⟩,⟨-8,-3923981107200⟩,⟨-6,1426902220800⟩,⟨-4,-713451110400⟩,⟨-2,475634073600⟩,⟨0,-416179814400⟩,⟨2,475634073600⟩,⟨4,-713451110400⟩,⟨6,1426902220800⟩,⟨8,-3923981107200⟩,⟨10,15695924428800⟩,⟨12,-102023508787200⟩,⟨14,1428329123020800⟩],14,1428329123020800⟩
def J : Axis := ⟨[⟨-13,-51011754393600⟩,⟨-11,3923981107200⟩,⟨-9,-653996851200⟩,⟨-7,178362777600⟩,⟨-5,-71345111040⟩,⟨-3,39636172800⟩,⟨-1,-29727129600⟩,⟨1,29727129600⟩,⟨3,-39636172800⟩,⟨5,71345111040⟩,⟨7,-178362777600⟩,⟨9,653996851200⟩,⟨11,-3923981107200⟩,⟨13,51011754393600⟩],13,51011754393600⟩
def base : ℕ := 2^254
def top : Term 3 := ⟨⟨1,10,2,by decide⟩,377793185071302⟩
def terms : List (Term 3) := [
  ⟨⟨1,0,0,by decide⟩,6342852376936071772837658003925⟩,
  ⟨⟨3,0,0,by decide⟩,232439792654043207053183677500⟩,
  ⟨⟨5,0,0,by decide⟩,4099712387462531275154537700⟩,
  ⟨⟨7,0,0,by decide⟩,34521477072853064064088500⟩,
  ⟨⟨9,0,0,by decide⟩,49860998660205078255000⟩,
  ⟨⟨1,2,0,by decide⟩,-237697206796944714111008550372⟩,
  ⟨⟨3,2,0,by decide⟩,-7457529795541434646611608100⟩,
  ⟨⟨5,2,0,by decide⟩,-88448438625769593575433768⟩,
  ⟨⟨7,2,0,by decide⟩,-265966974159976933383540⟩,
  ⟨⟨1,4,0,by decide⟩,3498235084878350684886719470⟩,
  ⟨⟨3,4,0,by decide⟩,77452152854677616006630100⟩,
  ⟨⟨5,4,0,by decide⟩,402780073106467185780420⟩,
  ⟨⟨1,6,0,by decide⟩,-23045310583760413618850180⟩,
  ⟨⟨3,6,0,by decide⟩,-248124253906413517733100⟩,
  ⟨⟨1,8,0,by decide⟩,55427085935494407819685⟩,
  ⟨⟨1,1,1,by decide⟩,116245500376183931047864851⟩,
  ⟨⟨3,1,1,by decide⟩,8525120489151048021840020⟩,
  ⟨⟨5,1,1,by decide⟩,3788438795066811832674⟩,
  ⟨⟨7,1,1,by decide⟩,7635985760222132613300⟩,
  ⟨⟨9,1,1,by decide⟩,159258105499068010435⟩,
  ⟨⟨1,3,1,by decide⟩,-40560978382679793361956060⟩,
  ⟨⟨3,3,1,by decide⟩,-1978333074246294381010500⟩,
  ⟨⟨5,3,1,by decide⟩,-95276821015133232192900⟩,
  ⟨⟨7,3,1,by decide⟩,-544042156083122396700⟩,
  ⟨⟨1,5,1,by decide⟩,2936921405437085824949730⟩,
  ⟨⟨3,5,1,by decide⟩,151595478943179004572300⟩,
  ⟨⟨5,5,1,by decide⟩,587714158453311940050⟩,
  ⟨⟨1,7,1,by decide⟩,-57151568285250413686140⟩,
  ⟨⟨3,7,1,by decide⟩,-250055328974157006300⟩,
  ⟨⟨1,9,1,by decide⟩,33224240026749252195⟩,
  ⟨⟨1,0,2,by decide⟩,-30127239858355954253332221114⟩,
  ⟨⟨3,0,2,by decide⟩,895408195070566484722658243⟩,
  ⟨⟨5,0,2,by decide⟩,-10114432717167621494227576⟩,
  ⟨⟨7,0,2,by decide⟩,50844119520770633312684⟩,
  ⟨⟨9,0,2,by decide⟩,-96194464249467934350⟩,
  ⟨⟨11,0,2,by decide⟩,7947649226685168⟩,
  ⟨⟨1,2,2,by decide⟩,-1019081718225221978804940998⟩,
  ⟨⟨3,2,2,by decide⟩,23900400612091793707367450⟩,
  ⟨⟨5,2,2,by decide⟩,-182017931229831260884320⟩,
  ⟨⟨7,2,2,by decide⟩,448064168064869070000⟩,
  ⟨⟨9,2,2,by decide⟩,-25536020842782450⟩,
  ⟨⟨1,4,2,by decide⟩,-14462323202745782345195480⟩,
  ⟨⟨3,4,2,by decide⟩,217829661347135146584275⟩,
  ⟨⟨5,4,2,by decide⟩,-759596240581773334740⟩,
  ⟨⟨7,4,2,by decide⟩,27984680375652000⟩,
  ⟨⟨1,6,2,by decide⟩,-85970041863087102845264⟩,
  ⟨⟨3,6,2,by decide⟩,525221385231442499600⟩,
  ⟨⟨5,6,2,by decide⟩,-10774101944626020⟩,
  ⟨⟨1,8,2,by decide⟩,-103591628612490048030⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 15 I = true := by decide +kernel
theorem rightCover : covered 14 J = true := by decide +kernel
theorem weightCert : WeightCertificate 15 14 1 1 (1) (15/13) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 15 14 1 1 (1) (15/13) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 15) (centeredLabels 14) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 15 14 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO120

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO120.certified
