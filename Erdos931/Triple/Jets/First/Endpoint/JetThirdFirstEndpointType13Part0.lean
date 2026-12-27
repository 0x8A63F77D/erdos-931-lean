module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT13B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B0J23 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 firstEndpointT13B0S0 firstEndpointT13B0S12
theorem firstEndpointT13B0 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) firstEndpointT13B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B0
theorem firstEndpointT13B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B1 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) firstEndpointT13B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B1
theorem firstEndpointT13B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B2 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) firstEndpointT13B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B2
theorem firstEndpointT13B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B3 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) firstEndpointT13B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B3
theorem firstEndpointT13B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B4 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) firstEndpointT13B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B4
theorem firstEndpointT13B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B5 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) firstEndpointT13B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B5
theorem firstEndpointT13B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B6 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) firstEndpointT13B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B6
theorem firstEndpointT13B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B7 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) firstEndpointT13B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B7
theorem firstEndpointT13B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B8 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) firstEndpointT13B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B8
theorem firstEndpointT13B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT13B9 : blockCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) firstEndpointT13B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13B9

end Conjectures.Erdos.P931.JetThirdCore
