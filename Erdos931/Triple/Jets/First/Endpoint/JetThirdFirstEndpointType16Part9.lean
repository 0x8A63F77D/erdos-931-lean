module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B30S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B30S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B30S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B30J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 firstEndpointT16B30S0 firstEndpointT16B30S12
theorem firstEndpointT16B30J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 firstEndpointT16B30J24 firstEndpointT16B30S24
theorem firstEndpointT16B30 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) firstEndpointT16B30J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B30
theorem firstEndpointT16B31S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B31S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B31J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 firstEndpointT16B31S0 firstEndpointT16B31S12
theorem firstEndpointT16B31 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) firstEndpointT16B31J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B31
theorem firstEndpointT16B32S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B32S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B32J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 firstEndpointT16B32S0 firstEndpointT16B32S12
theorem firstEndpointT16B32 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) firstEndpointT16B32J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B32
theorem firstEndpointT16B33S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B33 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) firstEndpointT16B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B33

end Conjectures.Erdos.P931.JetThirdCore
