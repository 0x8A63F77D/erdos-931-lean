module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B11S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B11S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B11S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B11S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B11S48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B11J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 12 fourthOpenT16B11S0 fourthOpenT16B11S12
theorem fourthOpenT16B11J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 12 fourthOpenT16B11J24 fourthOpenT16B11S24
theorem fourthOpenT16B11J48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 12 fourthOpenT16B11J36 fourthOpenT16B11S36
theorem fourthOpenT16B11J53 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 5 fourthOpenT16B11J48 fourthOpenT16B11S48
theorem fourthOpenT16B11 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 53 (by decide +kernel) fourthOpenT16B11J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B11

end Conjectures.Erdos.P931.JetThirdCore
