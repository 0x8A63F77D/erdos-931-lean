module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B22S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B22S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B22S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B22J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 firstEndpointT4B22S0 firstEndpointT4B22S12
theorem firstEndpointT4B22J31 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 firstEndpointT4B22J24 firstEndpointT4B22S24
theorem firstEndpointT4B22 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) firstEndpointT4B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B22
theorem firstEndpointT4B23S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B23S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B23J23 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 firstEndpointT4B23S0 firstEndpointT4B23S12
theorem firstEndpointT4B23 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) firstEndpointT4B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B23
theorem firstEndpointT4B24S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B24S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B24J16 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 firstEndpointT4B24S0 firstEndpointT4B24S12
theorem firstEndpointT4B24 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) firstEndpointT4B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B24
theorem firstEndpointT4B25S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B25 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) firstEndpointT4B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B25

end Conjectures.Erdos.P931.JetThirdCore
