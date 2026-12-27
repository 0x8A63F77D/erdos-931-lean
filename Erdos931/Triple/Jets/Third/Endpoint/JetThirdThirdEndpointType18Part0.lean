module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT18B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B0J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 thirdEndpointT18B0S0 thirdEndpointT18B0S12
theorem thirdEndpointT18B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) thirdEndpointT18B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B0
theorem thirdEndpointT18B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B1 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) thirdEndpointT18B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B1
theorem thirdEndpointT18B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) thirdEndpointT18B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B2
theorem thirdEndpointT18B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B3S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B3J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 thirdEndpointT18B3S0 thirdEndpointT18B3S12
theorem thirdEndpointT18B3 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) thirdEndpointT18B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B3
theorem thirdEndpointT18B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B4 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) thirdEndpointT18B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B4
theorem thirdEndpointT18B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B5 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) thirdEndpointT18B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B5
theorem thirdEndpointT18B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B6 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) thirdEndpointT18B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B6
theorem thirdEndpointT18B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B7 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) thirdEndpointT18B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B7
theorem thirdEndpointT18B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B8 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) thirdEndpointT18B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B8
theorem thirdEndpointT18B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B9 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) thirdEndpointT18B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B9
theorem thirdEndpointT18B10S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B10 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) thirdEndpointT18B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B10
theorem thirdEndpointT18B11S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT18B11 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) thirdEndpointT18B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18B11

end Conjectures.Erdos.P931.JetThirdCore
