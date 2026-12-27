module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT21B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B0S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B0J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 firstOpenT21B0S0 firstOpenT21B0S12
theorem firstOpenT21B0S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B0J31 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 firstOpenT21B0J24 firstOpenT21B0S24
theorem firstOpenT21B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) firstOpenT21B0J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B0
theorem firstOpenT21B1S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B1S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B1J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 firstOpenT21B1S0 firstOpenT21B1S12
theorem firstOpenT21B1 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) firstOpenT21B1J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B1
theorem firstOpenT21B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B2S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B2J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 firstOpenT21B2S0 firstOpenT21B2S12
theorem firstOpenT21B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) firstOpenT21B2J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B2
theorem firstOpenT21B3S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B3 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) firstOpenT21B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B3

end Conjectures.Erdos.P931.JetThirdCore
