module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B1S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B1S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B1S36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B1S48 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B1S60 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B1J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 firstEndpointT4B1S0 firstEndpointT4B1S12
theorem firstEndpointT4B1J36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 firstEndpointT4B1J24 firstEndpointT4B1S24
theorem firstEndpointT4B1J48 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 firstEndpointT4B1J36 firstEndpointT4B1S36
theorem firstEndpointT4B1J60 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 firstEndpointT4B1J48 firstEndpointT4B1S48
theorem firstEndpointT4B1J67 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 firstEndpointT4B1J60 firstEndpointT4B1S60
theorem firstEndpointT4B1 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) firstEndpointT4B1J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B1

end Conjectures.Erdos.P931.JetThirdCore
