module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B21S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B21S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B21S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B21S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B21J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 12 fourthOpenT16B21S0 fourthOpenT16B21S12
theorem fourthOpenT16B21J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 12 fourthOpenT16B21J24 fourthOpenT16B21S24
theorem fourthOpenT16B21J41 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 5 fourthOpenT16B21J36 fourthOpenT16B21S36
theorem fourthOpenT16B21 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 41 (by decide +kernel) fourthOpenT16B21J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B21
theorem fourthOpenT16B22S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B22S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B22S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B22J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 12 fourthOpenT16B22S0 fourthOpenT16B22S12
theorem fourthOpenT16B22J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 7 fourthOpenT16B22J24 fourthOpenT16B22S24
theorem fourthOpenT16B22 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 31 (by decide +kernel) fourthOpenT16B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B22

end Conjectures.Erdos.P931.JetThirdCore
