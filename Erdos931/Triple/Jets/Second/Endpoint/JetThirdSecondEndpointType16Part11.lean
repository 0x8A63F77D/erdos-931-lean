module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B45S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B45S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B45J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 secondEndpointT16B45S0 secondEndpointT16B45S12
theorem secondEndpointT16B45 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) secondEndpointT16B45J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B45
theorem secondEndpointT16B46S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B46 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) secondEndpointT16B46S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B46
theorem secondEndpointT16B47S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B47 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) secondEndpointT16B47S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B47
theorem secondEndpointT16B48S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B48 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) secondEndpointT16B48S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B48
theorem secondEndpointT16B49S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B49 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) secondEndpointT16B49S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B49
theorem secondEndpointT16B50S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B50 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) secondEndpointT16B50S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B50
theorem secondEndpointT16B51S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B51 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) secondEndpointT16B51S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B51
theorem secondEndpointT16B52S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B52 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) secondEndpointT16B52S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B52
theorem secondEndpointT16B53S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B53 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) secondEndpointT16B53S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B53
theorem secondEndpointT16B54S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B54 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) secondEndpointT16B54S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B54
theorem secondEndpointT16B55S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B55 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) secondEndpointT16B55S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B55
theorem secondEndpointT16B56S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B56 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) secondEndpointT16B56S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B56
theorem secondEndpointT16B57S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B57 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) secondEndpointT16B57S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B57
theorem secondEndpointT16B58S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B58 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) secondEndpointT16B58S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B58
theorem secondEndpointT16B59S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B59 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) secondEndpointT16B59S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B59

end Conjectures.Erdos.P931.JetThirdCore
