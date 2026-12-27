module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B6S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B6S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B6S36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B6S48 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B6S60 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B6J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 firstEndpointT10B6S0 firstEndpointT10B6S12
theorem firstEndpointT10B6J36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 firstEndpointT10B6J24 firstEndpointT10B6S24
theorem firstEndpointT10B6J48 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 firstEndpointT10B6J36 firstEndpointT10B6S36
theorem firstEndpointT10B6J60 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 firstEndpointT10B6J48 firstEndpointT10B6S48
theorem firstEndpointT10B6J67 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 firstEndpointT10B6J60 firstEndpointT10B6S60
theorem firstEndpointT10B6 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) firstEndpointT10B6J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B6

end Conjectures.Erdos.P931.JetThirdCore
