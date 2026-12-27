module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT17B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B0S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B0S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B0S48 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B0J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 firstEndpointT17B0S0 firstEndpointT17B0S12
theorem firstEndpointT17B0J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 firstEndpointT17B0J24 firstEndpointT17B0S24
theorem firstEndpointT17B0J48 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 firstEndpointT17B0J36 firstEndpointT17B0S36
theorem firstEndpointT17B0J53 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 firstEndpointT17B0J48 firstEndpointT17B0S48
theorem firstEndpointT17B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) firstEndpointT17B0J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B0

end Conjectures.Erdos.P931.JetThirdCore
