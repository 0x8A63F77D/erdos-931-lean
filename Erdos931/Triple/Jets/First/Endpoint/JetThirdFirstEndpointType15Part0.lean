module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT15B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 3, 1⟩ 0 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT15B0 : blockCheck firstEndpointCachedGroups ⟨1, 0, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 3, 1⟩ 0 0 2 (by decide +kernel) firstEndpointT15B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT15B0

end Conjectures.Erdos.P931.JetThirdCore
