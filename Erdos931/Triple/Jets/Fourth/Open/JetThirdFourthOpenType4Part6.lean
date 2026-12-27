module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B13S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B13S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B13S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B13S36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B13J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 fourthOpenT4B13S0 fourthOpenT4B13S12
theorem fourthOpenT4B13J36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 fourthOpenT4B13J24 fourthOpenT4B13S24
theorem fourthOpenT4B13J41 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 fourthOpenT4B13J36 fourthOpenT4B13S36
theorem fourthOpenT4B13 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) fourthOpenT4B13J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B13
theorem fourthOpenT4B14S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B14S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B14S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B14J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 fourthOpenT4B14S0 fourthOpenT4B14S12
theorem fourthOpenT4B14J31 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 fourthOpenT4B14J24 fourthOpenT4B14S24
theorem fourthOpenT4B14 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) fourthOpenT4B14J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B14

end Conjectures.Erdos.P931.JetThirdCore
