module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B2S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B2S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B2J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 firstEndpointT10B2S0 firstEndpointT10B2S12
theorem firstEndpointT10B2J31 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 firstEndpointT10B2J24 firstEndpointT10B2S24
theorem firstEndpointT10B2 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) firstEndpointT10B2J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B2
theorem firstEndpointT10B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B3S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B3J16 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 firstEndpointT10B3S0 firstEndpointT10B3S12
theorem firstEndpointT10B3 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) firstEndpointT10B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B3
theorem firstEndpointT10B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B4 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) firstEndpointT10B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B4
theorem firstEndpointT10B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B5 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) firstEndpointT10B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B5

end Conjectures.Erdos.P931.JetThirdCore
