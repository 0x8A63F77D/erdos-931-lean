module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B0S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B0S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B0S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B0S48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B0S60 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B0J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 fourthOpenT16B0S0 fourthOpenT16B0S12
theorem fourthOpenT16B0J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 fourthOpenT16B0J24 fourthOpenT16B0S24
theorem fourthOpenT16B0J48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 fourthOpenT16B0J36 fourthOpenT16B0S36
theorem fourthOpenT16B0J60 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 fourthOpenT16B0J48 fourthOpenT16B0S48
theorem fourthOpenT16B0J67 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 fourthOpenT16B0J60 fourthOpenT16B0S60
theorem fourthOpenT16B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) fourthOpenT16B0J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B0

end Conjectures.Erdos.P931.JetThirdCore
