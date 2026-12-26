module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockASlice0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockASlice12
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockASlice24
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockASlice36
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

theorem firstBlockAJoin24 :
    blockSlice firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 0 12 12
    firstBlockASlice0 firstBlockASlice12

theorem firstBlockAJoin36 :
    blockSlice firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 0 24 12
    firstBlockAJoin24 firstBlockASlice24

theorem firstBlockAJoin41 :
    blockSlice firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 0 36 5
    firstBlockAJoin36 firstBlockASlice36


theorem firstBlockAParams :
    (⟨0,0,1,1⟩ : TaylorType).blockHeight 0 0 = 9 ∧
    (⟨0,0,1,1⟩ : TaylorType).p12 = (-12) ∧ (⟨0,0,1,1⟩ : TaylorType).r12 = (12) := by decide +kernel

theorem firstBlockACheck : blockCheck firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 41
    (by rw [firstBlockAParams.1]; decide +kernel) firstBlockAJoin41

theorem firstBlockASemantic (z : Coord) (hz : z ∈ weightedCoords 9) :
    coeff3 (coeff2 (fullExpansion (firstOpenGroups.map ZJetGroup.toQ) 0 0 (-1) 1) 0 0)
      z.a z.b z.c = 0 := by
  have hz' : z ∈ weightedCoords ((⟨0,0,1,1⟩ : TaylorType).blockHeight 0 0) := by
    rw [firstBlockAParams.1]
    exact hz
  have hfast := blockCheck_sound firstOpenCachedGroups ⟨0,0,1,1⟩ 0 0 firstBlockACheck z hz'
  rw [firstBlockAParams.2.1, firstBlockAParams.2.2] at hfast
  have hz12 : z ∈ weightedCoords 12 := weightedCoords_complete 12 z (by
    have h := weightedCoords_sound 9 z hz
    omega)
  change fastRowZ firstOpenCachedGroups 0 0 (-12) 12 0 0 z = 0 at hfast
  rw [fastRow_eq firstOpenCachedGroups firstOpenCachedValid 0 0 (-12) 12 0 0 z hz12,
    firstOpenCachedSource] at hfast
  exact exactRowZ_sound firstOpenGroups 0 0 (-12) 12 (-1) 1
    (by norm_num) (by norm_num) firstOpenExponentBound 0 0 z hfast

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstBlockACheck
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstBlockASemantic
