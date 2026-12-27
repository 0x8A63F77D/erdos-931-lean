module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B2S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B2S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B2S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B2S36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B2S48 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 48 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B2J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 12 firstEndpointT4B2S0 firstEndpointT4B2S12
theorem firstEndpointT4B2J36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 12 firstEndpointT4B2J24 firstEndpointT4B2S24
theorem firstEndpointT4B2J48 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 12 firstEndpointT4B2J36 firstEndpointT4B2S36
theorem firstEndpointT4B2J53 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 53 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 5 firstEndpointT4B2J48 firstEndpointT4B2S48
theorem firstEndpointT4B2 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 53 (by decide +kernel) firstEndpointT4B2J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B2

end Conjectures.Erdos.P931.JetThirdCore
