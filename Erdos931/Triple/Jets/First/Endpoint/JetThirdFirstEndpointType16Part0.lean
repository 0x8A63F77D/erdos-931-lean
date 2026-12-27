module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B0S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B0S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B0S48 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B0S60 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B0J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 firstEndpointT16B0S0 firstEndpointT16B0S12
theorem firstEndpointT16B0J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 firstEndpointT16B0J24 firstEndpointT16B0S24
theorem firstEndpointT16B0J48 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 firstEndpointT16B0J36 firstEndpointT16B0S36
theorem firstEndpointT16B0J60 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 firstEndpointT16B0J48 firstEndpointT16B0S48
theorem firstEndpointT16B0J67 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 firstEndpointT16B0J60 firstEndpointT16B0S60
theorem firstEndpointT16B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) firstEndpointT16B0J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B0

end Conjectures.Erdos.P931.JetThirdCore
