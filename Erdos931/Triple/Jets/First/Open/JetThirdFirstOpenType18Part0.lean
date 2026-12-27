module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT18B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B0S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B0J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 firstOpenT18B0S0 firstOpenT18B0S12
theorem firstOpenT18B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) firstOpenT18B0J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B0
theorem firstOpenT18B1S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B1 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) firstOpenT18B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B1
theorem firstOpenT18B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) firstOpenT18B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B2
theorem firstOpenT18B3S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B3S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B3J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 firstOpenT18B3S0 firstOpenT18B3S12
theorem firstOpenT18B3 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) firstOpenT18B3J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B3
theorem firstOpenT18B4S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B4 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) firstOpenT18B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B4
theorem firstOpenT18B5S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B5 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) firstOpenT18B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B5
theorem firstOpenT18B6S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B6 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) firstOpenT18B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B6
theorem firstOpenT18B7S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B7 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) firstOpenT18B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B7
theorem firstOpenT18B8S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B8 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) firstOpenT18B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B8
theorem firstOpenT18B9S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B9 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) firstOpenT18B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B9
theorem firstOpenT18B10S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B10 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) firstOpenT18B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B10
theorem firstOpenT18B11S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT18B11 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) firstOpenT18B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18B11

end Conjectures.Erdos.P931.JetThirdCore
