module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT23B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 3⟩ 0 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT23B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 3⟩ 0 0 2 (by decide +kernel) thirdEndpointT23B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT23B0

end Conjectures.Erdos.P931.JetThirdCore
