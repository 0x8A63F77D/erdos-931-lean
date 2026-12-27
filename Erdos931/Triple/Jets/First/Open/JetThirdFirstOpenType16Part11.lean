module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B45S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B45S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B45J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 firstOpenT16B45S0 firstOpenT16B45S12
theorem firstOpenT16B45 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) firstOpenT16B45J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B45
theorem firstOpenT16B46S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B46 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) firstOpenT16B46S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B46
theorem firstOpenT16B47S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B47 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) firstOpenT16B47S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B47
theorem firstOpenT16B48S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B48 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) firstOpenT16B48S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B48
theorem firstOpenT16B49S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B49 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) firstOpenT16B49S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B49
theorem firstOpenT16B50S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B50 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) firstOpenT16B50S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B50
theorem firstOpenT16B51S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B51 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) firstOpenT16B51S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B51
theorem firstOpenT16B52S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B52 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) firstOpenT16B52S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B52
theorem firstOpenT16B53S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B53 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) firstOpenT16B53S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B53
theorem firstOpenT16B54S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B54 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) firstOpenT16B54S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B54
theorem firstOpenT16B55S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B55 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) firstOpenT16B55S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B55
theorem firstOpenT16B56S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B56 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) firstOpenT16B56S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B56
theorem firstOpenT16B57S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B57 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) firstOpenT16B57S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B57
theorem firstOpenT16B58S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B58 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) firstOpenT16B58S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B58
theorem firstOpenT16B59S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B59 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) firstOpenT16B59S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B59

end Conjectures.Erdos.P931.JetThirdCore
