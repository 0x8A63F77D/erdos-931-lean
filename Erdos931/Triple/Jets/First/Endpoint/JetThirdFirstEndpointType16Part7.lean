module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B21S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B21S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B21S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B21S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B21J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 12 firstEndpointT16B21S0 firstEndpointT16B21S12
theorem firstEndpointT16B21J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 12 firstEndpointT16B21J24 firstEndpointT16B21S24
theorem firstEndpointT16B21J41 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 5 firstEndpointT16B21J36 firstEndpointT16B21S36
theorem firstEndpointT16B21 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 41 (by decide +kernel) firstEndpointT16B21J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B21
theorem firstEndpointT16B22S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B22S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B22S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B22J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 12 firstEndpointT16B22S0 firstEndpointT16B22S12
theorem firstEndpointT16B22J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 7 firstEndpointT16B22J24 firstEndpointT16B22S24
theorem firstEndpointT16B22 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 31 (by decide +kernel) firstEndpointT16B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B22

end Conjectures.Erdos.P931.JetThirdCore
