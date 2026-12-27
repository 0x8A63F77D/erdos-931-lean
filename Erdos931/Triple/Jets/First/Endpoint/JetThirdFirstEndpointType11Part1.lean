module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT11B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B6 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) firstEndpointT11B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B6
theorem firstEndpointT11B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B7 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) firstEndpointT11B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B7
theorem firstEndpointT11B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B8 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) firstEndpointT11B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B8
theorem firstEndpointT11B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B9 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) firstEndpointT11B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B9
theorem firstEndpointT11B10S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B10 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) firstEndpointT11B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B10
theorem firstEndpointT11B11S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT11B11 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) firstEndpointT11B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11B11

end Conjectures.Erdos.P931.JetThirdCore
