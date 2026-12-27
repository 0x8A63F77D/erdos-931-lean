module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT0B5S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B5S12 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B5J23 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 11 firstEndpointT0B5S0 firstEndpointT0B5S12
theorem firstEndpointT0B5 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 23 (by decide +kernel) firstEndpointT0B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B5
theorem firstEndpointT0B6S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B6 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 1 11 (by decide +kernel) firstEndpointT0B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B6
theorem firstEndpointT0B7S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 2 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B7 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 2 4 (by decide +kernel) firstEndpointT0B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B7
theorem firstEndpointT0B8S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B8 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 3 1 (by decide +kernel) firstEndpointT0B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B8
theorem firstEndpointT0B9S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B9 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 0 11 (by decide +kernel) firstEndpointT0B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B9
theorem firstEndpointT0B10S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B10 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 1 4 (by decide +kernel) firstEndpointT0B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B10
theorem firstEndpointT0B11S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B11 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 2 1 (by decide +kernel) firstEndpointT0B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B11
theorem firstEndpointT0B12S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B12 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 0 4 (by decide +kernel) firstEndpointT0B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B12
theorem firstEndpointT0B13S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B13 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 1 1 (by decide +kernel) firstEndpointT0B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B13
theorem firstEndpointT0B14S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 4 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B14 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 4 0 1 (by decide +kernel) firstEndpointT0B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B14

end Conjectures.Erdos.P931.JetThirdCore
