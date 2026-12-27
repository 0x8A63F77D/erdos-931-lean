module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B5S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B5S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B5J23 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 firstEndpointT4B5S0 firstEndpointT4B5S12
theorem firstEndpointT4B5 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) firstEndpointT4B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B5
theorem firstEndpointT4B6S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B6S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B6J16 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 firstEndpointT4B6S0 firstEndpointT4B6S12
theorem firstEndpointT4B6 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) firstEndpointT4B6J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B6
theorem firstEndpointT4B7S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B7 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) firstEndpointT4B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B7
theorem firstEndpointT4B8S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B8 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) firstEndpointT4B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B8
theorem firstEndpointT4B9S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B9 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) firstEndpointT4B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B9
theorem firstEndpointT4B10S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B10 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) firstEndpointT4B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B10
theorem firstEndpointT4B11S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B11 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) firstEndpointT4B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B11

end Conjectures.Erdos.P931.JetThirdCore
