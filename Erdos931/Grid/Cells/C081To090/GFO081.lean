module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO081
open Finset
noncomputable section

def I : Axis := ⟨[⟨-11,-81749606400⟩,⟨-9,7431782400⟩,⟨-7,-1486356480⟩,⟨-5,495452160⟩,⟨-3,-247726080⟩,⟨-1,176947200⟩,⟨1,-176947200⟩,⟨3,247726080⟩,⟨5,-495452160⟩,⟨7,1486356480⟩,⟨9,-7431782400⟩,⟨11,81749606400⟩],11,81749606400⟩
def J : Axis := ⟨[⟨-10,3715891200⟩,⟨-8,-371589120⟩,⟨-6,82575360⟩,⟨-4,-30965760⟩,⟨-2,17694720⟩,⟨0,-14745600⟩,⟨2,17694720⟩,⟨4,-30965760⟩,⟨6,82575360⟩,⟨8,-371589120⟩,⟨10,3715891200⟩],10,3715891200⟩
def base : ℕ := 2^192
def top : Term 3 := ⟨⟨1,7,2,by decide⟩,48227285180954880⟩
def terms : List (Term 3) := [
  ⟨⟨1,1,0,by decide⟩,-57071395882827301586688⟩,
  ⟨⟨3,1,0,by decide⟩,-1044780300316952769024⟩,
  ⟨⟨5,1,0,by decide⟩,-16683129829483423488⟩,
  ⟨⟨1,3,0,by decide⟩,6171722741213277494400⟩,
  ⟨⟨3,3,0,by decide⟩,45311513025062793600⟩,
  ⟨⟨1,5,0,by decide⟩,-60305187192745017600⟩,
  ⟨⟨0,1,1,by decide⟩,42022843091920421169516⟩,
  ⟨⟨2,1,1,by decide⟩,8517373289697806888012⟩,
  ⟨⟨4,1,1,by decide⟩,-991358596438976612188⟩,
  ⟨⟨6,1,1,by decide⟩,62971319223740273060⟩,
  ⟨⟨0,3,1,by decide⟩,-2503743125604015988242⟩,
  ⟨⟨2,3,1,by decide⟩,51939384568315841940⟩,
  ⟨⟨4,3,1,by decide⟩,-74094139567705439490⟩,
  ⟨⟨0,5,1,by decide⟩,57138218751007205856⟩,
  ⟨⟨2,5,1,by decide⟩,24656900928951037824⟩,
  ⟨⟨0,7,1,by decide⟩,-1452891950426576088⟩,
  ⟨⟨1,1,2,by decide⟩,195703621356540763744⟩,
  ⟨⟨3,1,2,by decide⟩,-40690338103997853460⟩,
  ⟨⟨5,1,2,by decide⟩,-917130697347060504⟩,
  ⟨⟨7,1,2,by decide⟩,-17177550037027380⟩,
  ⟨⟨1,3,2,by decide⟩,239174614617630471041⟩,
  ⟨⟨3,3,2,by decide⟩,14403460688308540618⟩,
  ⟨⟨5,3,2,by decide⟩,81780584898962565⟩,
  ⟨⟨1,5,2,by decide⟩,-25772046828980322585⟩,
  ⟨⟨3,5,2,by decide⟩,-112937226757029675⟩,
  ⟨⟨0,1,3,by decide⟩,-316569335059571800050⟩,
  ⟨⟨2,1,3,by decide⟩,-7232538143788321410⟩,
  ⟨⟨4,1,3,by decide⟩,76961701388439450⟩,
  ⟨⟨6,1,3,by decide⟩,106906714139610⟩,
  ⟨⟨0,3,3,by decide⟩,-10495006205857834752⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 12 I = true := by decide +kernel
theorem rightCover : covered 11 J = true := by decide +kernel
theorem weightCert : WeightCertificate 12 11 1 1 (1) (6/5) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 12 11 1 1 (1) (6/5) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 12) (centeredLabels 11) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 12 11 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO081

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO081.certified
