module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B2S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B2S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B2S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B2J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 firstEndpointT16B2S0 firstEndpointT16B2S12
theorem firstEndpointT16B2J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 firstEndpointT16B2J24 firstEndpointT16B2S24
theorem firstEndpointT16B2J41 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 firstEndpointT16B2J36 firstEndpointT16B2S36
theorem firstEndpointT16B2 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) firstEndpointT16B2J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B2
theorem firstEndpointT16B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B3S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B3S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B3J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 firstEndpointT16B3S0 firstEndpointT16B3S12
theorem firstEndpointT16B3J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 firstEndpointT16B3J24 firstEndpointT16B3S24
theorem firstEndpointT16B3 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) firstEndpointT16B3J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B3

end Conjectures.Erdos.P931.JetThirdCore
