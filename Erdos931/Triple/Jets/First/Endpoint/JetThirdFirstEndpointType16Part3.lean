module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B4S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B4J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 firstEndpointT16B4S0 firstEndpointT16B4S12
theorem firstEndpointT16B4 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) firstEndpointT16B4J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B4
theorem firstEndpointT16B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B5S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B5J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 firstEndpointT16B5S0 firstEndpointT16B5S12
theorem firstEndpointT16B5 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) firstEndpointT16B5J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B5
theorem firstEndpointT16B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B6 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) firstEndpointT16B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B6
theorem firstEndpointT16B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B7 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) firstEndpointT16B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B7
theorem firstEndpointT16B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B8 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) firstEndpointT16B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B8
theorem firstEndpointT16B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B9 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) firstEndpointT16B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B9
theorem firstEndpointT16B10S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B10 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) firstEndpointT16B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B10

end Conjectures.Erdos.P931.JetThirdCore
