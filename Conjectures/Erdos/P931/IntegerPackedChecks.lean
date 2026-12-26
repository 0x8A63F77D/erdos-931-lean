module
public import Conjectures.Erdos.P931.IntegerMultiChecks

@[expose] public section

/-! A simultaneous check of every kernel vector, with one evaluation per matrix entry.
The columns of the vectors are packed in base 2^30. We bound every full integer
dot product before using division and remainder to extract the individual results. -/

namespace Conjectures.Erdos.P931.IntegerPackedChecks
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
noncomputable section

def binCoeff (u r : Nat) : Nat :=
  if r = 0 then 1 else if r = 1 then u else if r = 2 then u * (u - 1) / 2 else u.choose r

theorem binCoeff_eq (u r : Nat) : binCoeff u r = u.choose r := by
  unfold binCoeff
  split_ifs with h h h
  · rw [h, Nat.choose_zero_right]
  · rw [h, Nat.choose_one_right]
  · rw [h, Nat.choose_two_right]
  · rfl

def quickBin (u r b : Nat) : Nat := binCoeff u r * b ^ (u-r)

theorem quickBin_cast (u r b : Nat) (hu : u < 65536) :
    (quickBin u r b : ZMod 1009) = (binMod u r b : ZMod 1009) := by
  unfold quickBin binMod
  rw [binCoeff_eq]
  by_cases h : u < r
  · simp [h, Nat.choose_eq_zero_of_lt h]
  · simp only [h, ite_false, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      powModFast_sound b _ (by omega : u-r < 65536)]

def quickEntry {n : Nat} (i j a b : Nat) (rs : RowSpec) (m : Col n) : Nat :=
  if rs.x = 0 then
    if m.s = rs.t then quickBin m.u rs.r i * quickBin m.v rs.d j % 1009 else 0
  else
    if m.s < rs.t then 0
    else
      (quickBin m.u rs.r i * quickBin m.v rs.d j) *
        (binCoeff m.s rs.t * ((rs.y * a) ^ (m.s - rs.t) * (rs.x * b) ^ (n - m.s))) % 1009

theorem quickEntry_cast {n : Nat} (i j a b : Nat) (rs : RowSpec) (m : Col n)
    (hn : n < 65536) (hu : m.u < 65536) (hv : m.v < 65536) :
    (quickEntry i j a b rs m : ZMod 1009) =
      (scaledEntrySpecNat n i j a b rs m : ZMod 1009) := by
  have hs := m.bound
  unfold quickEntry scaledEntrySpecNat
  split_ifs <;> simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, binCoeff_eq,
    quickBin_cast _ _ _ hu, quickBin_cast _ _ _ hv,
    powModFast_sound _ _ (by omega : m.s - rs.t < 65536),
    powModFast_sound _ _ (by omega : n - m.s < 65536)]

theorem quickEntry_lt {n : Nat} (i j a b : Nat) (rs : RowSpec) (m : Col n) :
    quickEntry i j a b rs m < 1009 := by
  unfold quickEntry
  split_ifs <;> first | exact Nat.mod_lt _ (by decide) | decide

def radix : Nat := 1073741824

def encode (N : Nat) : List (List Nat) → List Nat
  | [] => List.replicate N 0
  | z :: zs => List.zipWith (fun x y => x + radix * y) z (encode N zs)

def digitsOK : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => Nat.beq (x % radix % 1009) 0 && digitsOK n (x / radix)

def dot {α : Type} (f : α → Nat) : List α → List Nat → Nat
  | c :: cs, z :: zs => f c * z + dot f cs zs
  | _, _ => 0

variable {α : Type} {N : Nat}
def valid (N : Nat) (zs : List (List Nat)) : Prop :=
  ∀ z ∈ zs, z.length = N ∧ ∀ x ∈ z, x < 1009

theorem length_encode {zs : List (List Nat)} (hv : valid N zs) :
    (encode N zs).length = N := by
  induction zs with
  | nil => simp [encode]
  | cons z zs ih =>
    have ht := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    simp [encode, ht, (hv z List.mem_cons_self).1]

theorem dot_add (f : α → Nat) (cs : List α) (z t : List Nat) (hl : z.length = t.length) :
    dot f cs (List.zipWith (fun x y => x + radix * y) z t) =
      dot f cs z + radix * dot f cs t := by
  induction cs generalizing z t with
  | nil => simp [dot]
  | cons c cs ih =>
    cases z with
    | nil =>
      cases t with
      | nil => simp [dot]
      | cons _ _ => simp at hl
    | cons x z =>
      cases t with
      | nil => simp at hl
      | cons y t =>
        rw [List.zipWith_cons_cons, dot, dot, dot, ih _ _ (by simpa using hl)]
        ring

theorem dot_bound (f : α → Nat) (hf : ∀ c, f c < 1009) (cs : List α) (z : List Nat)
    (hz : ∀ x ∈ z, x < 1009) : dot f cs z ≤ cs.length * 1016064 := by
  induction cs generalizing z with
  | nil => simp [dot]
  | cons c cs ih =>
    cases z with
    | nil => simp [dot]
    | cons w ws =>
      rw [dot, List.length_cons, Nat.succ_mul, Nat.add_comm _ 1016064]
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_lt_succ (hf c))
        (Nat.le_of_lt_succ (hz w List.mem_cons_self)))
        (ih ws fun x h => hz x (List.mem_cons_of_mem _ h))

theorem extract (f : α → Nat) (hf : ∀ c, f c < 1009) (cs : List α)
    (hc : cs.length ≤ 1000) (zs : List (List Nat)) (hv : valid N zs)
    (h : digitsOK zs.length (dot f cs (encode N zs)) = true) :
    ∀ z ∈ zs, dot f cs z % 1009 = 0 := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have ht : valid N zs := fun w hw => hv w (List.mem_cons_of_mem _ hw)
    have h0 := hv z List.mem_cons_self
    have hb : dot f cs z < radix := by
      have := dot_bound f hf cs z h0.2
      unfold radix
      omega
    rw [List.length_cons, digitsOK, encode, dot_add _ _ _ _ (h0.1.trans (length_encode ht).symm),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      Nat.div_eq_of_lt hb, Nat.zero_add, Bool.and_eq_true, Nat.beq_eq] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h.1
    · exact ih ht h.2 w hw

def checkRow {n : Nat} (k l count : Nat) (cs : List (Col n)) (p : List Nat) (rs : RowSpec) : Bool :=
  digitsOK count (dot (quickEntry (intMod1009 (labelZ k rs.i)) (intMod1009 (labelZ l rs.j))
    (tagModNat k rs.i) (tagModNat l rs.j) rs) cs p)

theorem dot_cast {n : Nat} (i j a b : Nat) (rs : RowSpec) (cs : List (Col n)) (z : List Nat)
    (hn : n < 65536) (hc : ∀ m ∈ cs, m.u < 65536 ∧ m.v < 65536) :
    (dot (quickEntry i j a b rs) cs z : ZMod 1009) = (dotSpecRow i j a b rs cs z : ZMod 1009) := by
  induction cs generalizing z with
  | nil => cases z <;> simp [dot, dotSpecRow]
  | cons c cs ih =>
    cases z with
    | nil => simp [dot, dotSpecRow]
    | cons w ws =>
      obtain ⟨hu, hv⟩ := hc c List.mem_cons_self
      rw [dot, Nat.cast_add, Nat.cast_mul, quickEntry_cast _ _ _ _ _ _ hn hu hv,
        ih ws (fun m h => hc m (List.mem_cons_of_mem _ h)), dotSpecRow]
      simp only [Nat.beq_eq]
      split_ifs with h h <;> simp [*]

theorem packed_sound {n : Nat} (k l : Nat) (cs : List (Col n)) (p : List Nat)
    (zs : List (List Nat)) (rs : RowSpec)
    (hn : n < 65536) (hN : N ≤ 1000) (hl : cs.length = N)
    (hc : (cs.all fun m => decide (m.u < 65536 ∧ m.v < 65536)) = true)
    (hv : (zs.all fun z => Nat.beq z.length N && z.all (fun x => decide (x < 1009))) = true)
    (hp : encode N zs = p)
    (h : checkRow k l zs.length cs p rs = true) :
    ∀ z ∈ zs, dotSpecRow (intMod1009 (labelZ k rs.i)) (intMod1009 (labelZ l rs.j))
      (tagModNat k rs.i) (tagModNat l rs.j) rs cs z % 1009 = 0 := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hc hv
  subst p
  intro z hz
  have hd := extract _ (quickEntry_lt _ _ _ _ rs) cs (hl ▸ hN) zs (N := N) hv h z hz
  rw [← ZMod.val_natCast, ← dot_cast _ _ _ _ _ _ _ hn hc, ZMod.val_natCast]
  exact hd

end
end Conjectures.Erdos.P931.IntegerPackedChecks

#print axioms Conjectures.Erdos.P931.IntegerPackedChecks.quickEntry_cast
#print axioms Conjectures.Erdos.P931.IntegerPackedChecks.quickEntry_lt
#print axioms Conjectures.Erdos.P931.IntegerPackedChecks.packed_sound
