module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT11B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B0S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B0J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 firstEndpointT11B0S0 firstEndpointT11B0S12
theorem firstEndpointT11B0J31 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 firstEndpointT11B0J24 firstEndpointT11B0S24
theorem firstEndpointT11B0 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) firstEndpointT11B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B0
theorem firstEndpointT11B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B1 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) firstEndpointT11B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B1
theorem firstEndpointT11B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B2S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B2J23 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 firstEndpointT11B2S0 firstEndpointT11B2S12
theorem firstEndpointT11B2 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) firstEndpointT11B2J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B2
theorem firstEndpointT11B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B3 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) firstEndpointT11B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B3
theorem firstEndpointT11B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B4S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B4J16 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 firstEndpointT11B4S0 firstEndpointT11B4S12
theorem firstEndpointT11B4 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) firstEndpointT11B4J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B4
theorem firstEndpointT11B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B5 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) firstEndpointT11B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B5

end Conjectures.Erdos.P931.JetThirdCore
