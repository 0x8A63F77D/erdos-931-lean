module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B3S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B3S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B3S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B3S36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B3J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 secondOpenT4B3S0 secondOpenT4B3S12
theorem secondOpenT4B3J36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 secondOpenT4B3J24 secondOpenT4B3S24
theorem secondOpenT4B3J41 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 secondOpenT4B3J36 secondOpenT4B3S36
theorem secondOpenT4B3 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) secondOpenT4B3J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B3
theorem secondOpenT4B4S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B4S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B4S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B4J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 secondOpenT4B4S0 secondOpenT4B4S12
theorem secondOpenT4B4J31 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 secondOpenT4B4J24 secondOpenT4B4S24
theorem secondOpenT4B4 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) secondOpenT4B4J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B4

end Conjectures.Erdos.P931.JetThirdCore
