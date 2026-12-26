module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO036
open Finset
noncomputable section

def I : Axis := ⟨[⟨-7,-645120⟩,⟨-5,92160⟩,⟨-3,-30720⟩,⟨-1,18432⟩,⟨1,-18432⟩,⟨3,30720⟩,⟨5,-92160⟩,⟨7,645120⟩],7,645120⟩
def J : Axis := ⟨[⟨-3,-48⟩,⟨-1,16⟩,⟨1,-16⟩,⟨3,48⟩],3,48⟩
def base : ℕ := 2^148
def top : Term 6 := ⟨⟨8,0,2,by decide⟩,1689692071389000000⟩
def terms : List (Term 6) := [
  ⟨⟨0,0,0,by decide⟩,-46432929496456521376727040000⟩,
  ⟨⟨2,0,0,by decide⟩,-65503863853159026812151398400⟩,
  ⟨⟨4,0,0,by decide⟩,37251556186250021351089766400⟩,
  ⟨⟨6,0,0,by decide⟩,-5368249292626464682593484800⟩,
  ⟨⟨8,0,0,by decide⟩,214161365903653599156633600⟩,
  ⟨⟨10,0,0,by decide⟩,-3131914705544272202956800⟩,
  ⟨⟨0,2,0,by decide⟩,14635142463609246213734400000⟩,
  ⟨⟨2,2,0,by decide⟩,-4779898474028397452328960000⟩,
  ⟨⟨4,2,0,by decide⟩,-127479137404503950622720000⟩,
  ⟨⟨6,2,0,by decide⟩,76392357880551482327040000⟩,
  ⟨⟨0,4,0,by decide⟩,-1048289506988824461312000000⟩,
  ⟨⟨2,4,0,by decide⟩,265720171569686249472000000⟩,
  ⟨⟨1,1,1,by decide⟩,9132626752766111121408000⟩,
  ⟨⟨3,1,1,by decide⟩,14448788887074994126848000⟩,
  ⟨⟨5,1,1,by decide⟩,-1679071013690376192000000⟩,
  ⟨⟨7,1,1,by decide⟩,32800095869553868800000⟩,
  ⟨⟨1,3,1,by decide⟩,-14332257510312084347289600⟩,
  ⟨⟨3,3,1,by decide⟩,1460448092948038837862400⟩,
  ⟨⟨0,0,2,by decide⟩,104132481018658577352000⟩,
  ⟨⟨2,0,2,by decide⟩,-21971238772880200608000⟩,
  ⟨⟨4,0,2,by decide⟩,5050105366129589040000⟩,
  ⟨⟨6,0,2,by decide⟩,-173102554197566112000⟩,
  ⟨⟨0,2,2,by decide⟩,11227658444993336371200⟩,
  ⟨⟨2,2,2,by decide⟩,3121039968469044326400⟩,
  ⟨⟨4,2,2,by decide⟩,-121132560408510617600⟩,
  ⟨⟨0,4,2,by decide⟩,-7025067387991296000000⟩,
  ⟨⟨1,1,3,by decide⟩,1215161268096614400⟩,
  ⟨⟨3,1,3,by decide⟩,-23676991167488000⟩,
  ⟨⟨0,0,4,by decide⟩,-39469176150416289⟩,
  ⟨⟨2,0,4,by decide⟩,1594413434299878⟩,
  ⟨⟨4,0,4,by decide⟩,-16193907665264⟩,
  ⟨⟨0,2,4,by decide⟩,126373996153125⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 8 I = true := by decide +kernel
theorem rightCover : covered 4 J = true := by decide +kernel
theorem weightCert : WeightCertificate 8 4 2 2 (7/4) (2) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 6 2 2).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 6) (lead : Col 6),
    WeightCertificate 8 4 2 2 (7/4) (2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 8) (centeredLabels 4) 2 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 8 4 2 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO036

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO036.certified
