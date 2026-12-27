module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT17B0S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B0S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B0S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B0S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B0S48 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B0J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 secondOpenT17B0S0 secondOpenT17B0S12
theorem secondOpenT17B0J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 secondOpenT17B0J24 secondOpenT17B0S24
theorem secondOpenT17B0J48 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 secondOpenT17B0J36 secondOpenT17B0S36
theorem secondOpenT17B0J53 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 secondOpenT17B0J48 secondOpenT17B0S48
theorem secondOpenT17B0 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) secondOpenT17B0J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B0

end Conjectures.Erdos.P931.JetThirdCore
