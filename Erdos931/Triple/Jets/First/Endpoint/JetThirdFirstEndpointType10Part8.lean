module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B22S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B22S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B22S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B22J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 firstEndpointT10B22S0 firstEndpointT10B22S12
theorem firstEndpointT10B22J31 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 firstEndpointT10B22J24 firstEndpointT10B22S24
theorem firstEndpointT10B22 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) firstEndpointT10B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B22
theorem firstEndpointT10B23S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B23S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B23J16 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 firstEndpointT10B23S0 firstEndpointT10B23S12
theorem firstEndpointT10B23 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) firstEndpointT10B23J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B23
theorem firstEndpointT10B24S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B24 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) firstEndpointT10B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B24
theorem firstEndpointT10B25S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B25 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) firstEndpointT10B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B25
theorem firstEndpointT10B26S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B26S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B26J23 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 firstEndpointT10B26S0 firstEndpointT10B26S12
theorem firstEndpointT10B26 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) firstEndpointT10B26J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B26

end Conjectures.Erdos.P931.JetThirdCore
