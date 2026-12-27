module
public import Erdos931.FiveThree.FiveThreePackedChecks

@[expose] public section

/-!
The smaller inverse certificates in cases 1, 11 and 12 use the original
30-bit limbs. Here the product quotient occupies at most 20 bits per slot.
The remaining 10 bits suffice for multiplication by 1009 and the diagonal
correction. These lemmas conclude the same checks as the direct evaluation.
-/

namespace Conjectures.Erdos.P931.Packed53.Width30

/-- One at the bottom of every 30-bit slot. -/
def ones (w : ℕ) : ℕ := ((1 <<< (30 * w)) - 1) / 1073741823

private theorem expand (w : ℕ) :
    1 <<< (30 * (w + 1)) = (1 <<< (30 * w)) * 1073741824 := by
  rw [Nat.mul_succ, Nat.shiftLeft_add, Nat.shiftLeft_eq]

private theorem ones_spec (w : ℕ) : 1073741823 * ones w + 1 = 1 <<< (30 * w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have e : (1 <<< (30 * (w + 1))) - 1 =
        1073741823 * (1 + 1073741824 * ones w) := by rw [expand]; omega
    unfold ones at *
    rw [e, Nat.mul_div_cancel_left _ (by decide)]
    rw [expand]
    omega

private theorem ones_succ (w : ℕ) : ones (w + 1) = 1 + 1073741824 * ones w := by
  have h := ones_spec (w + 1)
  rw [expand] at h
  have := ones_spec w
  omega

private theorem peel {w k x : ℕ} (hk : 2 ^ k - 1 < 1073741824)
    (h : x &&& ((2 ^ k - 1) * ones (w + 1)) = x) :
    x % 1073741824 < 2 ^ k ∧
    (x / 1073741824) &&& ((2 ^ k - 1) * ones w) = x / 1073741824 := by
  have e : (2 ^ k - 1) * ones (w + 1) =
      2 ^ k - 1 + 1073741824 * ((2 ^ k - 1) * ones w) := by
    rw [ones_succ, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  rw [e] at h
  have lo := congrArg (fun n : ℕ => n % 2 ^ 30) h
  have hi := congrArg (fun n : ℕ => n / 2 ^ 30) h
  rw [Nat.and_mod_two_pow, show 2 ^ 30 = (1073741824 : ℕ) from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.and_two_pow_sub_one_eq_mod] at lo
  rw [Nat.and_div_two_pow, show 2 ^ 30 = (1073741824 : ℕ) from rfl,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add] at hi
  have lt := Nat.mod_lt (x % 1073741824) (Nat.two_pow_pos k)
  rw [lo] at lt
  exact ⟨lt, hi⟩

/-- Simultaneously check that each digit lies below 1024, before and after adding 15. -/
def bound (w x : ℕ) : Bool :=
  let mask := 1023 * ones w
  let y := x + 15 * ones w
  (x &&& mask == x) && (y &&& mask == y)

theorem bound_sound {w x : ℕ} (h : bound w x = true) :
    checkLimbBoundB 30 1073741824 1009 w x = true := by
  induction w generalizing x with
  | zero =>
    have hx : x &&& 0 = x := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    rw [Nat.and_zero] at hx
    rw [← hx]
    rfl
  | succ w ih =>
    simp only [bound, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hb⟩ := peel (w := w) (k := 10) (by decide) h.1
    obtain ⟨hc, hd⟩ := peel (w := w) (k := 10) (by decide) h.2
    rw [ones_succ] at hc hd
    rw [show 2 ^ 10 = (1024 : ℕ) from rfl] at ha hc
    have hx : x % 1073741824 < 1009 := by omega
    have hy : (x + 15 * (1 + 1073741824 * ones w)) / 1073741824 =
        x / 1073741824 + 15 * ones w := by omega
    rw [hy] at hd
    rw [checkLimbBoundB, ite_eq_left hx, Nat.shiftRight_eq_div_pow]
    apply ih
    simp only [bound, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hb, hd⟩

private def delta (i j : ℕ) := if i < j then 0 else 1 <<< (30 * (i - j))

private theorem delta_step (i j : ℕ) :
    delta i j = (if i == j then 1 else 0) + 1073741824 * delta i (j + 1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [delta, h, show i < j + 1 by omega, ne_of_lt h]
  · simp [delta]
  · simp only [delta, ite_eq_right (not_lt.mpr h.le), ite_eq_right (show ¬ i < j + 1 by omega),
      beq_iff_eq, ite_eq_right (ne_of_gt h), Nat.zero_add]
    rw [show i - j = i - (j + 1) + 1 by omega, expand, Nat.mul_comm]

private theorem check {w i j q : ℕ} (h : q &&& (1048575 * ones w) = q) :
    checkLimbsB 30 1073741824 1009 w i j (1009 * q + delta i j) = true := by
  induction w generalizing j q with
  | zero => rfl
  | succ w ih =>
    obtain ⟨ha, hb⟩ := peel (w := w) (k := 20) (by decide) h
    change q % 1073741824 < 1048576 at ha
    have hb1 : (if i == j then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have hlt : 1009 * (q % 1073741824) + (if i == j then 1 else 0) < 1073741824 := by omega
    have hs : 1009 * q + delta i j =
        1009 * (q % 1073741824) + (if i == j then 1 else 0) +
          1073741824 * (1009 * (q / 1073741824) + delta i (j + 1)) := by
      rw [delta_step]
      omega
    have e : (1009 * q + delta i j) % 1073741824 % 1009 = (if i == j then 1 else 0) := by
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt (lt_of_le_of_lt hb1 (by decide : 1 < 1009))]
    have d : (1009 * q + delta i j) >>> 30 = 1009 * (q / 1073741824) + delta i (j + 1) := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = (1073741824 : ℕ) from rfl, hs,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [checkLimbsB, ite_eq_left (beq_iff_eq.mpr e), d]
    exact ih hb

/-- Verify the quotient and its 20-bit slots, precluding carries in the product. -/
def product (w i x : ℕ) : Bool :=
  let u := 1 <<< (30 * i)
  let q := (x - u) / 1009
  (x == 1009 * q + u) && (q &&& (1048575 * ones w) == q)

theorem product_sound {w i x : ℕ} (h : product w i x = true) :
    checkLimbsB 30 1073741824 1009 w i 0 x = true := by
  simp only [product, Bool.and_eq_true, beq_iff_eq] at h
  have hc := check (i := i) (j := 0) h.2
  simp only [delta, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hc
  rw [h.1]
  exact hc

/-- One 30-bit slot stores three 10-bit residues from three consecutive
blocks of the inverse row. Restore the original spacing before any checks. -/
def spread30 (k x : ℕ) : ℕ :=
  let mask := 1023 * ones k
  Nat.lor (Nat.land x mask)
    (Nat.shiftLeft (Nat.lor (Nat.land (Nat.shiftRight x 10) mask)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight x 20) mask) (30*k))) (30*k))

theorem bound_at {w : Nat} {ys : List ℕ} (h : ys.all (bound w) = true)
    (hl : ys.length = w) {i : ℕ} (hi : i < w) :
    checkLimbBoundB 30 1073741824 1009 w (ys.getD i 0) = true := by
  apply bound_sound
  have h' : i < ys.length := hl.symm ▸ hi
  rw [List.getD_eq_getElem _ _ h']
  exact List.all_eq_true.mp h _ (List.getElem_mem _)


/- The three smaller cases share n = 15. Each factor table depends on only
a few coordinates. Compute it once per distinct key and prove each value. -/
def tableU (i h : ℕ) : ℕ := table 64 (U ⟨i,h,0,false,0,0,0,0,0⟩)
def tableV (d j : ℕ) : ℕ := table 32 (V d ⟨0,0,j,false,0,0,0,0,0⟩)
def tableS (p : ℤ) (q l : ℕ) : ℕ := table 32 (S 15 ⟨0,0,0,false,0,0,p,q,l⟩)

theorem cached {w i d : ℕ} {r : RowSpec53} {f : ℕ → ℕ → ℕ → ℕ} {a b c : ℕ}
    (hu : tableU r.iIdx r.r = a) (hv : tableV d r.a = b)
    (hs : tableS r.p r.q r.c = c) (he : product w i (f a b c) = true) :
    product w i (f (table 64 (U r)) (table 32 (V d r)) (table 32 (S 15 r))) = true := by
  have au : table 64 (U r) = a := hu
  have av : table 32 (V d r) = b := hv
  have as' : table 32 (S 15 r) = c := hs
  rw [au, av, as']
  exact he

theorem tabU0 : tableU 0 0 = 0x1 := by decide +kernel
theorem tabU1 : tableU 0 1 = 0x400 := by decide +kernel
theorem tabU2 : tableU 0 2 = 0x100000 := by decide +kernel
theorem tabU3 : tableU 0 3 = 0x40000000 := by decide +kernel
theorem tabU4 : tableU 0 4 = 0x10000000000 := by decide +kernel
theorem tabU5 : tableU 0 5 = 0x4000000000000 := by decide +kernel
theorem tabU6 : tableU 0 6 = 0x1000000000000000 := by decide +kernel
theorem tabU7 : tableU 1 0 = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem tabU8 : tableU 1 1 = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem tabU9 : tableU 1 2 = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem tabU10 : tableU 1 3 = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem tabU11 : tableU 1 4 = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem tabU12 : tableU 1 5 = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem tabU13 : tableU 1 6 = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem tabU14 : tableU 2 0 = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem tabU15 : tableU 2 1 = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem tabU16 : tableU 2 2 = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem tabU17 : tableU 2 3 = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem tabU18 : tableU 2 4 = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem tabU19 : tableU 2 5 = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem tabU20 : tableU 2 6 = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel

theorem tabV0 : tableV 3 0 = 0x401 := by decide +kernel
theorem tabV1 : tableV 3 1 = 0x100400c03 := by decide +kernel
theorem tabV2 : tableV 3 2 = 0x40100200800c03 := by decide +kernel
theorem tabV3 : tableV 3 3 = 0x10040040100100400401 := by decide +kernel
theorem tabV4 : tableV 7 0 = 0x401 := by decide +kernel
theorem tabV5 : tableV 7 1 = 0x100401c07 := by decide +kernel
theorem tabV6 : tableV 7 2 = 0x40100601805415 := by decide +kernel
theorem tabV7 : tableV 7 3 = 0x10040140500f03c08c23 := by decide +kernel
theorem tabV8 : tableV 7 4 = 0x4010040100280a01405008c23 := by decide +kernel
theorem tabV9 : tableV 7 5 = 0x3c0fc030060180280a00f03c05415 := by decide +kernel
theorem tabV10 : tableV 7 6 = 0xf03c0781ec030040100140500601801c07 := by decide +kernel
theorem tabV11 : tableV 7 7 = 0x3c0f00f03c03c0f4010010040040100100400401 := by decide +kernel

theorem tabS0 : tableS (-192) 1 0 = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem tabS1 : tableS (-192) 1 1 = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem tabS2 : tableS (-192) 1 2 = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem tabS3 : tableS (-96) 1 0 = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem tabS4 : tableS (-96) 1 1 = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem tabS5 : tableS (-96) 1 2 = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem tabS6 : tableS (-96) 1 3 = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem tabS7 : tableS (-96) 1 4 = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem tabS8 : tableS (-96) 1 5 = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem tabS9 : tableS (-48) 1 0 = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem tabS10 : tableS (-48) 1 1 = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem tabS11 : tableS (-48) 1 2 = 0xbcacf5cb634093499e45d29e3c3adc813a541c7d655347ce32bc8cd686f510fedee6c3d840100000 := by decide +kernel
theorem tabS12 : tableS (-36) 1 0 = 0xe5dfb11bb762bae23bb55497f9ea579d1aff2782e82f70fef3f0286e9fbb7e82a29e80bfd1ff3401 := by decide +kernel
theorem tabS13 : tableS (-36) 1 1 = 0x91852543ae3469981828b873f75dc41d52120ed247b72b79a50ad0d82c0c49bea2b429d77a900400 := by decide +kernel
theorem tabS14 : tableS (-32) 1 0 = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem tabS15 : tableS (-32) 1 1 = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem tabS16 : tableS (-32) 1 2 = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem tabS17 : tableS (-24) 1 0 = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem tabS18 : tableS (-24) 1 1 = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem tabS19 : tableS (-24) 1 2 = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem tabS20 : tableS (-24) 1 3 = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem tabS21 : tableS (-16) 1 0 = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem tabS22 : tableS (-16) 1 1 = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem tabS23 : tableS (-16) 1 2 = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem tabS24 : tableS (-16) 1 3 = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem tabS25 : tableS (-16) 1 4 = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem tabS26 : tableS (-16) 1 5 = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem tabS27 : tableS (-12) 1 0 = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem tabS28 : tableS (-12) 1 1 = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem tabS29 : tableS (-12) 1 2 = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem tabS30 : tableS (-12) 1 3 = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem tabS31 : tableS (-12) 1 4 = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem tabS32 : tableS (-12) 1 5 = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem tabS33 : tableS (-12) 1 6 = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem tabS34 : tableS (-8) 1 0 = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem tabS35 : tableS (-8) 1 1 = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem tabS36 : tableS (-8) 1 2 = 0xdbb004eaf38a3417989cd85f35ef3c4110730cfd63aa8c630220a30ee63602b84e9980f640100000 := by decide +kernel
theorem tabS37 : tableS (-6) 1 0 = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem tabS38 : tableS (-6) 1 1 = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem tabS39 : tableS (-6) 1 2 = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem tabS40 : tableS (-6) 1 3 = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem tabS41 : tableS (-4) 1 0 = 0xe4418fadfa5e99a64994e330e4d4afb244a7997fa5457b7e3d1b4e1313c0c043cf8900ec410fb401 := by decide +kernel
theorem tabS42 : tableS 0 1 0 = 0x1 := by decide +kernel
theorem tabS43 : tableS 0 1 1 = 0x400 := by decide +kernel
theorem tabS44 : tableS 0 1 2 = 0x100000 := by decide +kernel
theorem tabS45 : tableS 0 1 3 = 0x40000000 := by decide +kernel
theorem tabS46 : tableS 0 1 4 = 0x10000000000 := by decide +kernel
theorem tabS47 : tableS 0 1 5 = 0x4000000000000 := by decide +kernel
theorem tabS48 : tableS 0 1 6 = 0x1000000000000000 := by decide +kernel
theorem tabS49 : tableS 0 1 7 = 0x400000000000000000 := by decide +kernel
theorem tabS50 : tableS 0 1 8 = 0x100000000000000000000 := by decide +kernel
theorem tabS51 : tableS 0 1 9 = 0x40000000000000000000000 := by decide +kernel
theorem tabS52 : tableS 0 1 10 = 0x10000000000000000000000000 := by decide +kernel
theorem tabS53 : tableS 0 1 11 = 0x4000000000000000000000000000 := by decide +kernel
theorem tabS54 : tableS 0 1 12 = 0x1000000000000000000000000000000 := by decide +kernel
theorem tabS55 : tableS 0 1 13 = 0x400000000000000000000000000000000 := by decide +kernel
theorem tabS56 : tableS 0 1 14 = 0x100000000000000000000000000000000000 := by decide +kernel
theorem tabS57 : tableS 0 1 15 = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem tabS58 : tableS 4 1 0 = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem tabS59 : tableS 4 1 1 = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem tabS60 : tableS 4 1 2 = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem tabS61 : tableS 4 1 3 = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem tabS62 : tableS 8 1 0 = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem tabS63 : tableS 8 1 1 = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem tabS64 : tableS 8 1 2 = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem tabS65 : tableS 8 1 3 = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem tabS66 : tableS 8 1 4 = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem tabS67 : tableS 8 1 5 = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem tabS68 : tableS 8 1 6 = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem tabS69 : tableS 8 3 0 = 0x3791808e7bb1955695af2d20f3001800e77335948ac5246fdd7c731ea7d61d224b180ebea1a71b9f := by decide +kernel
theorem tabS70 : tableS 12 1 0 = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem tabS71 : tableS 12 1 1 = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem tabS72 : tableS 12 1 2 = 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000 := by decide +kernel
theorem tabS73 : tableS 16 1 0 = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem tabS74 : tableS 16 1 1 = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem tabS75 : tableS 16 1 2 = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem tabS76 : tableS 16 1 3 = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem tabS77 : tableS 24 1 0 = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem tabS78 : tableS 24 1 1 = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem tabS79 : tableS 24 1 2 = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem tabS80 : tableS 24 1 3 = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem tabS81 : tableS 24 1 4 = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem tabS82 : tableS 24 1 5 = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem tabS83 : tableS 48 1 0 = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem tabS84 : tableS 48 1 1 = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem tabS85 : tableS 48 1 2 = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem tabS86 : tableS 48 1 3 = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem tabS87 : tableS 48 1 4 = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem tabS88 : tableS 48 1 5 = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem tabS89 : tableS 48 1 6 = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem tabS90 : tableS 96 1 0 = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem tabS91 : tableS 96 1 1 = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem tabS92 : tableS 96 1 2 = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem tabS93 : tableS 96 1 3 = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem tabS94 : tableS 144 1 0 = 0x8e03c9379a9870e913d92a34a28382c2667b936aec5c0e12fbb24369de74a25f68297e5862c24001 := by decide +kernel
theorem tabS95 : tableS 144 1 1 = 0xd4e057e38ce9bba667ed30dedae195928cbb73e2a69ecd19e49490097c9379c69e1593a4d2000400 := by decide +kernel

end Conjectures.Erdos.P931.Packed53.Width30

#print axioms Conjectures.Erdos.P931.Packed53.Width30.product_sound
#print axioms Conjectures.Erdos.P931.Packed53.Width30.bound_at
