module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B12S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B12S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B12S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B12S36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B12S48 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 48 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B12J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 12 firstEndpointT10B12S0 firstEndpointT10B12S12
theorem firstEndpointT10B12J36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 12 firstEndpointT10B12J24 firstEndpointT10B12S24
theorem firstEndpointT10B12J48 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 12 firstEndpointT10B12J36 firstEndpointT10B12S36
theorem firstEndpointT10B12J53 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 53 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 5 firstEndpointT10B12J48 firstEndpointT10B12S48
theorem firstEndpointT10B12 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 0 53 (by decide +kernel) firstEndpointT10B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B12

end Conjectures.Erdos.P931.JetThirdCore
