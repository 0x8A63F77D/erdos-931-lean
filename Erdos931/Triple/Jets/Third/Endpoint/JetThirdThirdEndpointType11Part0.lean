module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT11B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B0S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B0J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 thirdEndpointT11B0S0 thirdEndpointT11B0S12
theorem thirdEndpointT11B0J31 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 thirdEndpointT11B0J24 thirdEndpointT11B0S24
theorem thirdEndpointT11B0 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) thirdEndpointT11B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B0
theorem thirdEndpointT11B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B1 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) thirdEndpointT11B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B1
theorem thirdEndpointT11B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B2S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B2J23 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 thirdEndpointT11B2S0 thirdEndpointT11B2S12
theorem thirdEndpointT11B2 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) thirdEndpointT11B2J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B2
theorem thirdEndpointT11B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B3 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) thirdEndpointT11B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B3
theorem thirdEndpointT11B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B4S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B4J16 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 thirdEndpointT11B4S0 thirdEndpointT11B4S12
theorem thirdEndpointT11B4 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) thirdEndpointT11B4J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B4
theorem thirdEndpointT11B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT11B5 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) thirdEndpointT11B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11B5

end Conjectures.Erdos.P931.JetThirdCore
