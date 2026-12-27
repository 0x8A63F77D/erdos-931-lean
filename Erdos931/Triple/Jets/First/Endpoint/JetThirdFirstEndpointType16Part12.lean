module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B60S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B60 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) firstEndpointT16B60S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B60
theorem firstEndpointT16B61S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B61 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) firstEndpointT16B61S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B61
theorem firstEndpointT16B62S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B62 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) firstEndpointT16B62S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B62
theorem firstEndpointT16B63S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B63 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) firstEndpointT16B63S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B63
theorem firstEndpointT16B64S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B64 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) firstEndpointT16B64S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B64
theorem firstEndpointT16B65S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B65 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) firstEndpointT16B65S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B65

end Conjectures.Erdos.P931.JetThirdCore
