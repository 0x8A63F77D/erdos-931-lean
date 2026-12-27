module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B3S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B3S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B3S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B3S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B3J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 thirdEndpointT4B3S0 thirdEndpointT4B3S12
theorem thirdEndpointT4B3J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 thirdEndpointT4B3J24 thirdEndpointT4B3S24
theorem thirdEndpointT4B3J41 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 thirdEndpointT4B3J36 thirdEndpointT4B3S36
theorem thirdEndpointT4B3 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) thirdEndpointT4B3J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B3
theorem thirdEndpointT4B4S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B4S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B4S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B4J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 thirdEndpointT4B4S0 thirdEndpointT4B4S12
theorem thirdEndpointT4B4J31 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 thirdEndpointT4B4J24 thirdEndpointT4B4S24
theorem thirdEndpointT4B4 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) thirdEndpointT4B4J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B4

end Conjectures.Erdos.P931.JetThirdCore
