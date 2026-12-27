module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT18B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B0S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B0J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 firstEndpointT18B0S0 firstEndpointT18B0S12
theorem firstEndpointT18B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) firstEndpointT18B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B0
theorem firstEndpointT18B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B1 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) firstEndpointT18B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B1
theorem firstEndpointT18B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B2 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) firstEndpointT18B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B2
theorem firstEndpointT18B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B3S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B3J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 firstEndpointT18B3S0 firstEndpointT18B3S12
theorem firstEndpointT18B3 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) firstEndpointT18B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B3
theorem firstEndpointT18B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B4 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) firstEndpointT18B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B4
theorem firstEndpointT18B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B5 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) firstEndpointT18B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B5
theorem firstEndpointT18B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B6 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) firstEndpointT18B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B6
theorem firstEndpointT18B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B7 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) firstEndpointT18B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B7
theorem firstEndpointT18B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B8 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) firstEndpointT18B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B8
theorem firstEndpointT18B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B9 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) firstEndpointT18B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B9
theorem firstEndpointT18B10S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B10 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) firstEndpointT18B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B10
theorem firstEndpointT18B11S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT18B11 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) firstEndpointT18B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18B11

end Conjectures.Erdos.P931.JetThirdCore
