module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B3S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B3S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B3S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B3S36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B3J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 firstEndpointT4B3S0 firstEndpointT4B3S12
theorem firstEndpointT4B3J36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 firstEndpointT4B3J24 firstEndpointT4B3S24
theorem firstEndpointT4B3J41 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 firstEndpointT4B3J36 firstEndpointT4B3S36
theorem firstEndpointT4B3 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) firstEndpointT4B3J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B3
theorem firstEndpointT4B4S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B4S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B4S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B4J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 firstEndpointT4B4S0 firstEndpointT4B4S12
theorem firstEndpointT4B4J31 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 firstEndpointT4B4J24 firstEndpointT4B4S24
theorem firstEndpointT4B4 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) firstEndpointT4B4J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B4

end Conjectures.Erdos.P931.JetThirdCore
