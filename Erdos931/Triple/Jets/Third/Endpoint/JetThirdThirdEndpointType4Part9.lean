module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B26S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B26 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) thirdEndpointT4B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B26
theorem thirdEndpointT4B27S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B27 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) thirdEndpointT4B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B27
theorem thirdEndpointT4B28S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B28 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) thirdEndpointT4B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B28
theorem thirdEndpointT4B29S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B29 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) thirdEndpointT4B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B29
theorem thirdEndpointT4B30S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B30S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B30J16 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 thirdEndpointT4B30S0 thirdEndpointT4B30S12
theorem thirdEndpointT4B30 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) thirdEndpointT4B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B30
theorem thirdEndpointT4B31S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B31 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) thirdEndpointT4B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B31
theorem thirdEndpointT4B32S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B32 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) thirdEndpointT4B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B32
theorem thirdEndpointT4B33S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B33 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) thirdEndpointT4B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B33
theorem thirdEndpointT4B34S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B34 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) thirdEndpointT4B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B34
theorem thirdEndpointT4B35S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B35 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) thirdEndpointT4B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B35
theorem thirdEndpointT4B36S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B36 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) thirdEndpointT4B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B36
theorem thirdEndpointT4B37S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B37 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) thirdEndpointT4B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B37
theorem thirdEndpointT4B38S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B38 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) thirdEndpointT4B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B38
theorem thirdEndpointT4B39S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B39 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) thirdEndpointT4B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B39
theorem thirdEndpointT4B40S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B40 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) thirdEndpointT4B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B40
theorem thirdEndpointT4B41S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B41 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) thirdEndpointT4B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B41

end Conjectures.Erdos.P931.JetThirdCore
