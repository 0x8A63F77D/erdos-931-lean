module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B26S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B26 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) secondEndpointT4B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B26
theorem secondEndpointT4B27S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B27 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) secondEndpointT4B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B27
theorem secondEndpointT4B28S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B28 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) secondEndpointT4B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B28
theorem secondEndpointT4B29S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B29 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) secondEndpointT4B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B29
theorem secondEndpointT4B30S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B30S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B30J16 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 secondEndpointT4B30S0 secondEndpointT4B30S12
theorem secondEndpointT4B30 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) secondEndpointT4B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B30
theorem secondEndpointT4B31S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B31 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) secondEndpointT4B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B31
theorem secondEndpointT4B32S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B32 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) secondEndpointT4B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B32
theorem secondEndpointT4B33S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B33 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) secondEndpointT4B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B33
theorem secondEndpointT4B34S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B34 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) secondEndpointT4B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B34
theorem secondEndpointT4B35S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B35 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) secondEndpointT4B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B35
theorem secondEndpointT4B36S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B36 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) secondEndpointT4B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B36
theorem secondEndpointT4B37S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B37 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) secondEndpointT4B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B37
theorem secondEndpointT4B38S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B38 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) secondEndpointT4B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B38
theorem secondEndpointT4B39S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B39 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) secondEndpointT4B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B39
theorem secondEndpointT4B40S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B40 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) secondEndpointT4B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B40
theorem secondEndpointT4B41S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B41 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) secondEndpointT4B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B41

end Conjectures.Erdos.P931.JetThirdCore
