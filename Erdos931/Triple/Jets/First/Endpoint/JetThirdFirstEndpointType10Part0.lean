module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0S36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0S48 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 48 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0S60 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 60 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0S72 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 72 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B0J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 12 firstEndpointT10B0S0 firstEndpointT10B0S12
theorem firstEndpointT10B0J36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 12 firstEndpointT10B0J24 firstEndpointT10B0S24
theorem firstEndpointT10B0J48 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 12 firstEndpointT10B0J36 firstEndpointT10B0S36
theorem firstEndpointT10B0J60 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 12 firstEndpointT10B0J48 firstEndpointT10B0S48
theorem firstEndpointT10B0J72 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 12 firstEndpointT10B0J60 firstEndpointT10B0S60
theorem firstEndpointT10B0J83 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 11 firstEndpointT10B0J72 firstEndpointT10B0S72
theorem firstEndpointT10B0 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 83 (by decide +kernel) firstEndpointT10B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B0

end Conjectures.Erdos.P931.JetThirdCore
