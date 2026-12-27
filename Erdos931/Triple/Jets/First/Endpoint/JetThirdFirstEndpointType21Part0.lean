module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT21B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B0S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B0J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 firstEndpointT21B0S0 firstEndpointT21B0S12
theorem firstEndpointT21B0J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 firstEndpointT21B0J24 firstEndpointT21B0S24
theorem firstEndpointT21B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) firstEndpointT21B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B0
theorem firstEndpointT21B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B1S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B1J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 firstEndpointT21B1S0 firstEndpointT21B1S12
theorem firstEndpointT21B1 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) firstEndpointT21B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B1
theorem firstEndpointT21B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B2S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B2J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 firstEndpointT21B2S0 firstEndpointT21B2S12
theorem firstEndpointT21B2 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) firstEndpointT21B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B2
theorem firstEndpointT21B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B3 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) firstEndpointT21B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B3

end Conjectures.Erdos.P931.JetThirdCore
