module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT11B0S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B0S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B0J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 firstOpenT11B0S0 firstOpenT11B0S12
theorem firstOpenT11B0S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B0J31 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 firstOpenT11B0J24 firstOpenT11B0S24
theorem firstOpenT11B0 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) firstOpenT11B0J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B0
theorem firstOpenT11B1S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B1 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) firstOpenT11B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B1
theorem firstOpenT11B2S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B2S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B2J23 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 firstOpenT11B2S0 firstOpenT11B2S12
theorem firstOpenT11B2 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) firstOpenT11B2J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B2
theorem firstOpenT11B3S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B3 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) firstOpenT11B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B3
theorem firstOpenT11B4S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B4S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B4J16 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 firstOpenT11B4S0 firstOpenT11B4S12
theorem firstOpenT11B4 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) firstOpenT11B4J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B4
theorem firstOpenT11B5S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B5 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) firstOpenT11B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B5

end Conjectures.Erdos.P931.JetThirdCore
