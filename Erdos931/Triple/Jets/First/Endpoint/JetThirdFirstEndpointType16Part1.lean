module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B1S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B1S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B1S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B1S48 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 48 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B1J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 12 firstEndpointT16B1S0 firstEndpointT16B1S12
theorem firstEndpointT16B1J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 12 firstEndpointT16B1J24 firstEndpointT16B1S24
theorem firstEndpointT16B1J48 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 12 firstEndpointT16B1J36 firstEndpointT16B1S36
theorem firstEndpointT16B1J53 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 5 firstEndpointT16B1J48 firstEndpointT16B1S48
theorem firstEndpointT16B1 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 53 (by decide +kernel) firstEndpointT16B1J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B1

end Conjectures.Erdos.P931.JetThirdCore
