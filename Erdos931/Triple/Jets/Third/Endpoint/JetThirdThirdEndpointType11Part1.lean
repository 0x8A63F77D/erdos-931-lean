module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT11B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B6 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) thirdEndpointT11B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B6
theorem thirdEndpointT11B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B7 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) thirdEndpointT11B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B7
theorem thirdEndpointT11B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B8 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) thirdEndpointT11B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B8
theorem thirdEndpointT11B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B9 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) thirdEndpointT11B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B9
theorem thirdEndpointT11B10S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B10 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) thirdEndpointT11B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B10
theorem thirdEndpointT11B11S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B11 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) thirdEndpointT11B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B11

end Conjectures.Erdos.P931.JetThirdCore
