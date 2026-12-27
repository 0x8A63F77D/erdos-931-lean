module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B7S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B7S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B7S36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B7J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 thirdEndpointT10B7S0 thirdEndpointT10B7S12
theorem thirdEndpointT10B7J36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 thirdEndpointT10B7J24 thirdEndpointT10B7S24
theorem thirdEndpointT10B7J41 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 thirdEndpointT10B7J36 thirdEndpointT10B7S36
theorem thirdEndpointT10B7 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) thirdEndpointT10B7J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B7
theorem thirdEndpointT10B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B8S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B8J23 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 thirdEndpointT10B8S0 thirdEndpointT10B8S12
theorem thirdEndpointT10B8 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) thirdEndpointT10B8J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B8
theorem thirdEndpointT10B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B9 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) thirdEndpointT10B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B9
theorem thirdEndpointT10B10S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B10 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) thirdEndpointT10B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B10
theorem thirdEndpointT10B11S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B11 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) thirdEndpointT10B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B11

end Conjectures.Erdos.P931.JetThirdCore
