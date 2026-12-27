module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT13B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B0J23 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 thirdEndpointT13B0S0 thirdEndpointT13B0S12
theorem thirdEndpointT13B0 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) thirdEndpointT13B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B0
theorem thirdEndpointT13B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B1 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) thirdEndpointT13B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B1
theorem thirdEndpointT13B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B2 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) thirdEndpointT13B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B2
theorem thirdEndpointT13B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B3 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) thirdEndpointT13B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B3
theorem thirdEndpointT13B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B4 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) thirdEndpointT13B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B4
theorem thirdEndpointT13B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B5 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) thirdEndpointT13B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B5
theorem thirdEndpointT13B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B6 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) thirdEndpointT13B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B6
theorem thirdEndpointT13B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B7 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) thirdEndpointT13B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B7
theorem thirdEndpointT13B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B8 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) thirdEndpointT13B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B8
theorem thirdEndpointT13B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT13B9 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) thirdEndpointT13B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13B9

end Conjectures.Erdos.P931.JetThirdCore
