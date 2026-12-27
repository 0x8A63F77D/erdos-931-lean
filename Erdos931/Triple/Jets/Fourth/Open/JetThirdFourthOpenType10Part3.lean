module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B6S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B6S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B6S36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B6S48 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B6S60 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B6J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 fourthOpenT10B6S0 fourthOpenT10B6S12
theorem fourthOpenT10B6J36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 fourthOpenT10B6J24 fourthOpenT10B6S24
theorem fourthOpenT10B6J48 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 fourthOpenT10B6J36 fourthOpenT10B6S36
theorem fourthOpenT10B6J60 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 fourthOpenT10B6J48 fourthOpenT10B6S48
theorem fourthOpenT10B6J67 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 fourthOpenT10B6J60 fourthOpenT10B6S60
theorem fourthOpenT10B6 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) fourthOpenT10B6J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B6

end Conjectures.Erdos.P931.JetThirdCore
