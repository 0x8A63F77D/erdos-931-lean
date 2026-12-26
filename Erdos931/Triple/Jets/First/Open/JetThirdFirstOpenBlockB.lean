module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice12
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice24
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice36
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice48
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice60
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockBSlice72
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

theorem firstBlockBJoin24 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 12 12
    firstBlockBSlice0 firstBlockBSlice12

theorem firstBlockBJoin36 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 24 12
    firstBlockBJoin24 firstBlockBSlice24

theorem firstBlockBJoin48 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 36 12
    firstBlockBJoin36 firstBlockBSlice36

theorem firstBlockBJoin60 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 60 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 48 12
    firstBlockBJoin48 firstBlockBSlice48

theorem firstBlockBJoin72 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 72 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 60 12
    firstBlockBJoin60 firstBlockBSlice60

theorem firstBlockBJoin83 :
    blockSlice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 83 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 0 72 11
    firstBlockBJoin72 firstBlockBSlice72


theorem firstBlockBParams :
    (⟨0,1,1,1⟩ : TaylorType).blockHeight 0 0 = 12 ∧
    (⟨0,1,1,1⟩ : TaylorType).p12 = (-12) ∧ (⟨0,1,1,1⟩ : TaylorType).r12 = (-6) := by decide +kernel

theorem firstBlockBCheck : blockCheck firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 83
    (by rw [firstBlockBParams.1]; decide +kernel) firstBlockBJoin83

theorem firstBlockBSemantic (z : Coord) (hz : z ∈ weightedCoords 12) :
    coeff3 (coeff2 (fullExpansion (firstOpenGroups.map ZJetGroup.toQ) 0 1 (-1) (-1/2)) 0 0)
      z.a z.b z.c = 0 := by
  have hz' : z ∈ weightedCoords ((⟨0,1,1,1⟩ : TaylorType).blockHeight 0 0) := by
    rw [firstBlockBParams.1]
    exact hz
  have hfast := blockCheck_sound firstOpenCachedGroups ⟨0,1,1,1⟩ 0 0 firstBlockBCheck z hz'
  rw [firstBlockBParams.2.1, firstBlockBParams.2.2] at hfast
  have hz12 : z ∈ weightedCoords 12 := weightedCoords_complete 12 z (by
    have h := weightedCoords_sound 12 z hz
    omega)
  change fastRowZ firstOpenCachedGroups 0 1 (-12) (-6) 0 0 z = 0 at hfast
  rw [fastRow_eq firstOpenCachedGroups firstOpenCachedValid 0 1 (-12) (-6) 0 0 z hz12,
    firstOpenCachedSource] at hfast
  exact exactRowZ_sound firstOpenGroups 0 1 (-12) (-6) (-1) (-1/2)
    (by norm_num) (by norm_num) firstOpenExponentBound 0 0 z hfast

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstBlockBCheck
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstBlockBSemantic
