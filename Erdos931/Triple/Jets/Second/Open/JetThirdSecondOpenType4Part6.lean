module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B13S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B13S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B13S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B13S36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B13J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 secondOpenT4B13S0 secondOpenT4B13S12
theorem secondOpenT4B13J36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 secondOpenT4B13J24 secondOpenT4B13S24
theorem secondOpenT4B13J41 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 secondOpenT4B13J36 secondOpenT4B13S36
theorem secondOpenT4B13 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) secondOpenT4B13J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B13
theorem secondOpenT4B14S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B14S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B14S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B14J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 secondOpenT4B14S0 secondOpenT4B14S12
theorem secondOpenT4B14J31 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 secondOpenT4B14J24 secondOpenT4B14S24
theorem secondOpenT4B14 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) secondOpenT4B14J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B14

end Conjectures.Erdos.P931.JetThirdCore
