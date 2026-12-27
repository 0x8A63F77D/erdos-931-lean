module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B26S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B26 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) firstEndpointT4B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B26
theorem firstEndpointT4B27S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B27 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) firstEndpointT4B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B27
theorem firstEndpointT4B28S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B28 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) firstEndpointT4B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B28
theorem firstEndpointT4B29S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B29 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) firstEndpointT4B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B29
theorem firstEndpointT4B30S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B30S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B30J16 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 firstEndpointT4B30S0 firstEndpointT4B30S12
theorem firstEndpointT4B30 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) firstEndpointT4B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B30
theorem firstEndpointT4B31S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B31 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) firstEndpointT4B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B31
theorem firstEndpointT4B32S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B32 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) firstEndpointT4B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B32
theorem firstEndpointT4B33S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B33 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) firstEndpointT4B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B33
theorem firstEndpointT4B34S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B34 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) firstEndpointT4B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B34
theorem firstEndpointT4B35S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B35 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) firstEndpointT4B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B35
theorem firstEndpointT4B36S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B36 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) firstEndpointT4B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B36
theorem firstEndpointT4B37S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B37 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) firstEndpointT4B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B37
theorem firstEndpointT4B38S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B38 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) firstEndpointT4B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B38
theorem firstEndpointT4B39S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B39 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) firstEndpointT4B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B39
theorem firstEndpointT4B40S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B40 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) firstEndpointT4B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B40
theorem firstEndpointT4B41S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B41 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) firstEndpointT4B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B41

end Conjectures.Erdos.P931.JetThirdCore
