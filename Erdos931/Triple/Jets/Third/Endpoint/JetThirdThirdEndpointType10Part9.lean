module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B27S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B27 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) thirdEndpointT10B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B27
theorem thirdEndpointT10B28S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B28 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) thirdEndpointT10B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B28
theorem thirdEndpointT10B29S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B29 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) thirdEndpointT10B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B29
theorem thirdEndpointT10B30S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B30S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B30J16 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 thirdEndpointT10B30S0 thirdEndpointT10B30S12
theorem thirdEndpointT10B30 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) thirdEndpointT10B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B30
theorem thirdEndpointT10B31S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B31 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) thirdEndpointT10B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B31
theorem thirdEndpointT10B32S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B32 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) thirdEndpointT10B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B32
theorem thirdEndpointT10B33S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B33 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) thirdEndpointT10B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B33
theorem thirdEndpointT10B34S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B34 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) thirdEndpointT10B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B34
theorem thirdEndpointT10B35S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B35 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) thirdEndpointT10B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B35
theorem thirdEndpointT10B36S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B36 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) thirdEndpointT10B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B36
theorem thirdEndpointT10B37S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B37 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) thirdEndpointT10B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B37
theorem thirdEndpointT10B38S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B38 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) thirdEndpointT10B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B38
theorem thirdEndpointT10B39S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B39 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) thirdEndpointT10B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B39
theorem thirdEndpointT10B40S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B40 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) thirdEndpointT10B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B40
theorem thirdEndpointT10B41S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B41 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) thirdEndpointT10B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B41

end Conjectures.Erdos.P931.JetThirdCore
