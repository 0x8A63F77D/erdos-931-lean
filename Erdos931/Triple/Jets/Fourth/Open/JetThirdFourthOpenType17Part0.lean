module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT17B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B0S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B0S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B0S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B0S48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B0J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 fourthOpenT17B0S0 fourthOpenT17B0S12
theorem fourthOpenT17B0J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 fourthOpenT17B0J24 fourthOpenT17B0S24
theorem fourthOpenT17B0J48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 fourthOpenT17B0J36 fourthOpenT17B0S36
theorem fourthOpenT17B0J53 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 fourthOpenT17B0J48 fourthOpenT17B0S48
theorem fourthOpenT17B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) fourthOpenT17B0J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B0

end Conjectures.Erdos.P931.JetThirdCore
