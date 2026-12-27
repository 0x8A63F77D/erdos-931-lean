module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B22S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B22S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B22S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B22J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 thirdEndpointT4B22S0 thirdEndpointT4B22S12
theorem thirdEndpointT4B22J31 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 thirdEndpointT4B22J24 thirdEndpointT4B22S24
theorem thirdEndpointT4B22 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) thirdEndpointT4B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B22
theorem thirdEndpointT4B23S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B23S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B23J23 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 thirdEndpointT4B23S0 thirdEndpointT4B23S12
theorem thirdEndpointT4B23 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) thirdEndpointT4B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B23
theorem thirdEndpointT4B24S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B24S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B24J16 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 thirdEndpointT4B24S0 thirdEndpointT4B24S12
theorem thirdEndpointT4B24 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) thirdEndpointT4B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B24
theorem thirdEndpointT4B25S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B25 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) thirdEndpointT4B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B25

end Conjectures.Erdos.P931.JetThirdCore
