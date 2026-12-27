module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B12S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B12S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B12S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B12S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B12J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 fourthOpenT16B12S0 fourthOpenT16B12S12
theorem fourthOpenT16B12J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 fourthOpenT16B12J24 fourthOpenT16B12S24
theorem fourthOpenT16B12J41 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 fourthOpenT16B12J36 fourthOpenT16B12S36
theorem fourthOpenT16B12 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) fourthOpenT16B12J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B12
theorem fourthOpenT16B13S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B13S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B13S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B13J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 fourthOpenT16B13S0 fourthOpenT16B13S12
theorem fourthOpenT16B13J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 fourthOpenT16B13J24 fourthOpenT16B13S24
theorem fourthOpenT16B13 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) fourthOpenT16B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B13

end Conjectures.Erdos.P931.JetThirdCore
