module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT19B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT19B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 7 (by decide +kernel) firstEndpointT19B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT19B0
theorem firstEndpointT19B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT19B1 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 4 (by decide +kernel) firstEndpointT19B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT19B1
theorem firstEndpointT19B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT19B2 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 2 (by decide +kernel) firstEndpointT19B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT19B2
theorem firstEndpointT19B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT19B3 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 1 (by decide +kernel) firstEndpointT19B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT19B3

end Conjectures.Erdos.P931.JetThirdCore
