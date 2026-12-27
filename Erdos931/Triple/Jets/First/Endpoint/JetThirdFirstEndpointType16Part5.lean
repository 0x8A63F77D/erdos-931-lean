module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B12S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B12S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B12S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B12S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B12J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 firstEndpointT16B12S0 firstEndpointT16B12S12
theorem firstEndpointT16B12J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 firstEndpointT16B12J24 firstEndpointT16B12S24
theorem firstEndpointT16B12J41 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 firstEndpointT16B12J36 firstEndpointT16B12S36
theorem firstEndpointT16B12 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) firstEndpointT16B12J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B12
theorem firstEndpointT16B13S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B13S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B13S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B13J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 firstEndpointT16B13S0 firstEndpointT16B13S12
theorem firstEndpointT16B13J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 firstEndpointT16B13J24 firstEndpointT16B13S24
theorem firstEndpointT16B13 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) firstEndpointT16B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B13

end Conjectures.Erdos.P931.JetThirdCore
