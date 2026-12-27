module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray056 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray057 : [⟨1,1,1,3,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray058 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray059 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray060 : [⟨1,1,1,4,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,1,1,5,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray063 : [⟨1,1,1,6,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed056To063 : [
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,3,3⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩,
  ⟨1,1,1,4,2⟩,
  ⟨1,1,1,5,0⟩,
  ⟨1,1,1,5,1⟩,
  ⟨1,1,1,6,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray056 (all_append _ _ _ ray057 (all_append _ _ _ ray058 (all_append _ _ _ ray059 (all_append _ _ _ ray060 (all_append _ _ _ ray061 (all_append _ _ _ ray062 ray063)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed056To063

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray064 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray065 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray066 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray067 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray068 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray069 : [⟨1,1,2,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray070 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray071 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed064To071 : [
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,0,5⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray064 (all_append _ _ _ ray065 (all_append _ _ _ ray066 (all_append _ _ _ ray067 (all_append _ _ _ ray068 (all_append _ _ _ ray069 (all_append _ _ _ ray070 ray071)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed064To071

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray072 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray073 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray074 : [⟨1,1,2,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray075 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray076 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray077 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray078 : [⟨1,1,2,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray079 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed072To079 : [
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,1,4⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,2,3⟩,
  ⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray072 (all_append _ _ _ ray073 (all_append _ _ _ ray074 (all_append _ _ _ ray075 (all_append _ _ _ ray076 (all_append _ _ _ ray077 (all_append _ _ _ ray078 ray079)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed072To079
