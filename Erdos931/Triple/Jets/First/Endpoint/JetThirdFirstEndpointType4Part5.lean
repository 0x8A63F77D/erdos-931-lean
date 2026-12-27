module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B12S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B12S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B12S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B12S36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B12S48 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B12J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 12 firstEndpointT4B12S0 firstEndpointT4B12S12
theorem firstEndpointT4B12J36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 12 firstEndpointT4B12J24 firstEndpointT4B12S24
theorem firstEndpointT4B12J48 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 12 firstEndpointT4B12J36 firstEndpointT4B12S36
theorem firstEndpointT4B12J53 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 5 firstEndpointT4B12J48 firstEndpointT4B12S48
theorem firstEndpointT4B12 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 53 (by decide +kernel) firstEndpointT4B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B12

end Conjectures.Erdos.P931.JetThirdCore
