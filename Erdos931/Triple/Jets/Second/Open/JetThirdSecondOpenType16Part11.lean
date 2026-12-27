module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B45S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B45S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B45J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 secondOpenT16B45S0 secondOpenT16B45S12
theorem secondOpenT16B45 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) secondOpenT16B45J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B45
theorem secondOpenT16B46S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B46 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) secondOpenT16B46S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B46
theorem secondOpenT16B47S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B47 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) secondOpenT16B47S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B47
theorem secondOpenT16B48S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B48 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) secondOpenT16B48S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B48
theorem secondOpenT16B49S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B49 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) secondOpenT16B49S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B49
theorem secondOpenT16B50S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B50 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) secondOpenT16B50S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B50
theorem secondOpenT16B51S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B51 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) secondOpenT16B51S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B51
theorem secondOpenT16B52S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B52 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) secondOpenT16B52S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B52
theorem secondOpenT16B53S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B53 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) secondOpenT16B53S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B53
theorem secondOpenT16B54S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B54 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) secondOpenT16B54S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B54
theorem secondOpenT16B55S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B55 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) secondOpenT16B55S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B55
theorem secondOpenT16B56S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B56 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) secondOpenT16B56S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B56
theorem secondOpenT16B57S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B57 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) secondOpenT16B57S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B57
theorem secondOpenT16B58S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B58 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) secondOpenT16B58S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B58
theorem secondOpenT16B59S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B59 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) secondOpenT16B59S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B59

end Conjectures.Erdos.P931.JetThirdCore
