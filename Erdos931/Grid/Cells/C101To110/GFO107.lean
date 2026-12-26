module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO107
open Finset
noncomputable section

def I : Axis := ⟨[⟨-13,-51011754393600⟩,⟨-11,3923981107200⟩,⟨-9,-653996851200⟩,⟨-7,178362777600⟩,⟨-5,-71345111040⟩,⟨-3,39636172800⟩,⟨-1,-29727129600⟩,⟨1,29727129600⟩,⟨3,-39636172800⟩,⟨5,71345111040⟩,⟨7,-178362777600⟩,⟨9,653996851200⟩,⟨11,-3923981107200⟩,⟨13,51011754393600⟩],13,51011754393600⟩
def J : Axis := ⟨[⟨-13,-51011754393600⟩,⟨-11,3923981107200⟩,⟨-9,-653996851200⟩,⟨-7,178362777600⟩,⟨-5,-71345111040⟩,⟨-3,39636172800⟩,⟨-1,-29727129600⟩,⟨1,29727129600⟩,⟨3,-39636172800⟩,⟨5,71345111040⟩,⟨7,-178362777600⟩,⟨9,653996851200⟩,⟨11,-3923981107200⟩,⟨13,51011754393600⟩],13,51011754393600⟩
def base : ℕ := 2^292
def top : Term 4 := ⟨⟨0,10,2,by decide⟩,25303151680042287051⟩
def terms : List (Term 4) := [
  ⟨⟨0,0,0,by decide⟩,1395209414656332849758457828555⟩,
  ⟨⟨2,0,0,by decide⟩,53762847765045579980494219350⟩,
  ⟨⟨4,0,0,by decide⟩,945161666906008503528187065⟩,
  ⟨⟨6,0,0,by decide⟩,7888781492636840255426400⟩,
  ⟨⟨8,0,0,by decide⟩,12701053158545639558880⟩,
  ⟨⟨0,2,0,by decide⟩,-48074614255220579158733478306⟩,
  ⟨⟨2,2,0,by decide⟩,-1529614001784097601850578100⟩,
  ⟨⟨4,2,0,by decide⟩,-18165483995805668597001234⟩,
  ⟨⟨6,2,0,by decide⟩,-58720323781637100733920⟩,
  ⟨⟨0,4,0,by decide⟩,635571173091501531046167005⟩,
  ⟨⟨2,4,0,by decide⟩,14190917836152641000142726⟩,
  ⟨⟨4,4,0,by decide⟩,77569215117553919759769⟩,
  ⟨⟨0,6,0,by decide⟩,-3747231368891143183130080⟩,
  ⟨⟨2,6,0,by decide⟩,-41782008133077321269160⟩,
  ⟨⟨0,8,0,by decide⟩,8171559599902636158650⟩,
  ⟨⟨1,1,1,by decide⟩,-3487053030319349414007552⟩,
  ⟨⟨3,1,1,by decide⟩,21702242123744129271018240⟩,
  ⟨⟨5,1,1,by decide⟩,-1263649047739189316502528⟩,
  ⟨⟨7,1,1,by decide⟩,29676122573114157866880⟩,
  ⟨⟨1,3,1,by decide⟩,-19630830781903264622724480⟩,
  ⟨⟨3,3,1,by decide⟩,52143729216520292596224⟩,
  ⟨⟨5,3,1,by decide⟩,-97367541865237727766144⟩,
  ⟨⟨1,5,1,by decide⟩,1105896257721373382584320⟩,
  ⟨⟨3,5,1,by decide⟩,94178671376936166599040⟩,
  ⟨⟨1,7,1,by decide⟩,-26363329793344197139200⟩,
  ⟨⟨0,0,2,by decide⟩,-1395209414656332849758457828555⟩,
  ⟨⟨2,0,2,by decide⟩,45679961449465956406163150352⟩,
  ⟨⟨4,0,2,by decide⟩,-556971994287730717142086640⟩,
  ⟨⟨6,0,2,by decide⟩,2759622519842961846877804⟩,
  ⟨⟨8,0,2,by decide⟩,-2632009665530226515105⟩,
  ⟨⟨10,0,2,by decide⟩,-11546574501519168111⟩,
  ⟨⟨0,2,2,by decide⟩,-51361416846887869303298651844⟩,
  ⟨⟨2,2,2,by decide⟩,1359082500462116673129846960⟩,
  ⟨⟨4,2,2,by decide⟩,-10749597137429034212467524⟩,
  ⟨⟨6,2,2,by decide⟩,15262689428166519279864⟩,
  ⟨⟨8,2,2,by decide⟩,68805239504943716775⟩,
  ⟨⟨0,4,2,by decide⟩,-855338735208417530487441570⟩,
  ⟨⟨2,4,2,by decide⟩,14030042233712031821221620⟩,
  ⟨⟨4,4,2,by decide⟩,-29037199273315018306290⟩,
  ⟨⟨6,4,2,by decide⟩,-162439423185758428710⟩,
  ⟨⟨0,6,2,by decide⟩,-6101314226044958886415632⟩,
  ⟨⟨2,6,2,by decide⟩,18342992350059804818160⟩,
  ⟨⟨4,6,2,by decide⟩,189952577542804666590⟩,
  ⟨⟨2,8,2,by decide⟩,-110074971040513073595⟩,
  ⟨⟨1,1,3,by decide⟩,-3291059372768575211232000⟩,
  ⟨⟨3,1,3,by decide⟩,37979478778277127611520⟩,
  ⟨⟨5,1,3,by decide⟩,-128293372374403332096⟩,
  ⟨⟨7,1,3,by decide⟩,108907862747688576⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 14 I = true := by decide +kernel
theorem rightCover : covered 14 J = true := by decide +kernel
theorem weightCert : WeightCertificate 14 14 2 1 (1) (14/13) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 4 2 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 4) (lead : Col 4),
    WeightCertificate 14 14 2 1 (1) (14/13) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 14) (centeredLabels 14) 2 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 14 14 2 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO107

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO107.certified
