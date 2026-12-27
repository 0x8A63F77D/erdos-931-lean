module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT17B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B0S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B0J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 firstOpenT17B0S0 firstOpenT17B0S12
theorem firstOpenT17B0S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B0J36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 firstOpenT17B0J24 firstOpenT17B0S24
theorem firstOpenT17B0S36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B0J48 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 firstOpenT17B0J36 firstOpenT17B0S36
theorem firstOpenT17B0S48 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B0J53 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 firstOpenT17B0J48 firstOpenT17B0S48
theorem firstOpenT17B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) firstOpenT17B0J53

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B0

end Conjectures.Erdos.P931.JetThirdCore
