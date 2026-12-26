module
public import Conjectures.Erdos.P931.FourThreeFieldEntryDefs

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K]

theorem bridgeNegOnePow_mod (n : ℕ) :
    (-1:K)^n = (-1:K)^(n%2) := calc
  _ = (-1:K)^(n%2+2*(n/2)) := by rw [Nat.mod_add_div]
  _ = _ := by rw [pow_add,pow_mul]; norm_num

def bridgeLabelBin (v d : ℕ) (j : K) : K :=
  (v.choose d : K)*j^(v-d)

/-- Reflection of the late label has one common sign, independent of
any column with the prescribed v-parity. -/
theorem bridgeLabelReflect (j : K) (v d ε : ℕ) (hv : v%2=ε%2) :
    bridgeLabelBin v d (-j) = (-1:K)^(ε+d)*bridgeLabelBin v d j := by
  by_cases hd : d ≤ v
  · have hpar : (v-d)%2 = (ε+d)%2 := by omega
    have hs : (-1:K)^(v-d) = (-1:K)^(ε+d) := by
      rw [bridgeNegOnePow_mod (K:=K) (v-d), bridgeNegOnePow_mod (K:=K) (ε+d), hpar]
    unfold bridgeLabelBin
    rw [show -j = (-1:K)*j by ring, mul_pow, hs]
    ring
  · have h0 : v.choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [bridgeLabelBin,h0]

/-- Simultaneous reflection of the early label, residue centre and
residue slope gives one common sign for every column with u+s even. -/
theorem bridgeXZReflect (i z h : K) (r c f u s t : ℕ)
    (hpar : (u+s)%2=0) :
    bridgeXZEntry (-i) (-z) (-h) r c f u s t =
      (-1:K)^(r+c)*bridgeXZEntry i z h r c f u s t := by
  by_cases hv : bridgeXZValid r c f u s t
  · obtain ⟨hr,hf,hc,hl⟩ := hv
    have hv' : bridgeXZValid r c f u s t := ⟨hr,hf,hc,hl⟩
    let A := u-r
    let B := s+t-c-f
    let C' := t-f
    have he : (A+B+C')%2=(r+c)%2 := by
      dsimp [A,B,C']
      omega
    have hs : (-1:K)^(A+B+C') = (-1:K)^(r+c) := by
      rw [bridgeNegOnePow_mod (K:=K) (A+B+C'), bridgeNegOnePow_mod (K:=K) (r+c), he]
    simp only [bridgeXZEntry, ite_eq_left hv']
    rw [show -i=(-1:K)*i by ring, show -z=(-1:K)*z by ring,
      show -h=(-1:K)*h by ring, mul_pow, mul_pow, mul_pow]
    change (u.choose r:K)*((-1:K)^A*i^A)*(t.choose f:K)*
        (s.choose (c+f-t):K)*((-1:K)^B*z^B)*((-1:K)^C'*h^C') =
      (-1:K)^(r+c)*((u.choose r:K)*i^A*(t.choose f:K)*
        (s.choose (c+f-t):K)*z^B*h^C')
    rw [← hs, pow_add, pow_add]
    ring
  · simp [bridgeXZEntry,hv]

#print axioms bridgeNegOnePow_mod
#print axioms bridgeLabelReflect
#print axioms bridgeXZReflect

end Conjectures.Erdos.P931.FourThree
