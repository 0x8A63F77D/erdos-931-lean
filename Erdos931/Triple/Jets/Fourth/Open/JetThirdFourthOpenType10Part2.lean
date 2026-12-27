module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B2S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B2S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B2J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 fourthOpenT10B2S0 fourthOpenT10B2S12
theorem fourthOpenT10B2J31 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 fourthOpenT10B2J24 fourthOpenT10B2S24
theorem fourthOpenT10B2 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) fourthOpenT10B2J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B2
theorem fourthOpenT10B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B3S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B3J16 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 fourthOpenT10B3S0 fourthOpenT10B3S12
theorem fourthOpenT10B3 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) fourthOpenT10B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B3
theorem fourthOpenT10B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B4 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) fourthOpenT10B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B4
theorem fourthOpenT10B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B5 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) fourthOpenT10B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B5

end Conjectures.Erdos.P931.JetThirdCore
