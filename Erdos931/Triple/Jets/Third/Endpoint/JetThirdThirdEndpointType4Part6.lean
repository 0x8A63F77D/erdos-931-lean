module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B13S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B13S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B13S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B13S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B13J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 thirdEndpointT4B13S0 thirdEndpointT4B13S12
theorem thirdEndpointT4B13J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 thirdEndpointT4B13J24 thirdEndpointT4B13S24
theorem thirdEndpointT4B13J41 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 thirdEndpointT4B13J36 thirdEndpointT4B13S36
theorem thirdEndpointT4B13 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) thirdEndpointT4B13J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B13
theorem thirdEndpointT4B14S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B14S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B14S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B14J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 thirdEndpointT4B14S0 thirdEndpointT4B14S12
theorem thirdEndpointT4B14J31 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 thirdEndpointT4B14J24 thirdEndpointT4B14S24
theorem thirdEndpointT4B14 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) thirdEndpointT4B14J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B14

end Conjectures.Erdos.P931.JetThirdCore
