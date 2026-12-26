/-
  lib/acc/AccB3Main.lean — T46 shared library, P vs NP cell 5' (round 965, W66quad Q3). **The third count bit needs
  quartic wires in XOR-of-MOD_6.** coverJ, cover4: if the product functional of the target is nonzero at JQ q beta
  for every beta, the gates together keep all 2^n beta alive. Bk sums over the block quadruples
  (x, m + y, 2m + w, 3m + u), x, y, w, u < m (distinct by blk_dst); Bk_sv embeds them into the all-quadruple count
  SV4 of AccB3Gate. With b3_nz (AccB3Nz) and gate4: main_b3: any XOR of MOD_6 gates (weights below 6) computing
  b3 (cnt) on n >= 4m inputs has m^4 <= 9600 W, W the number of wires. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Gate
import lib.acc.AccW65Proof
namespace LibAccB3Main
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr Lf_xor)
open LibAccM6Lf (St gate6_zero)
open LibAccSurvDP (bsum bsum_le bsum_one bsum_gsum)
open LibAccSurvQ (JQ sv)
open LibAccW65Sum (gs_le gs_mulr gs_mull gs_swap gs_pos gs_pre gs_shift S)
open LibAccM2M3And (Lf_xs sum_nz le_gsum)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccSubXor (upd cntB bne)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW65Stmt (wiresM)
open LibAccW65Proof (one_le3 st2)

theorem coverJ (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (J : Nat → Nat) (hT : Lf J n T ≠ .z) :
    1 ≤ gsum (fun g => gsum (fun j => ind (!Nat.beq (St J (a g) j n) 2)) 3) r := by
  have e : Lf J n (xsF (fun g y => h g (md 6 (sw (a g) y n))) r) = Lf J n T := Lf_congr _ n _ _ hC
  rw [Lf_xs] at e
  obtain ⟨g, hg, hgz⟩ := sum_nz _ r (by rw [e]; exact hT)
  refine Nat.le_trans ?_ (le_gsum _ r g hg)
  refine one_le3 _ (fun h0 h1 h2 => hgz ?_)
  refine gate6_zero J (h g) (a g) n (fun i _ => ha g i) (fun j hj => ?_)
  match j, hj with
  | 0, _ => exact st2 _ h0
  | 1, _ => exact st2 _ h1
  | 2, _ => exact st2 _ h2
  | k + 3, hk => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

theorem cover4 (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (q : Nat → Bool) (hT : ∀ β, Lf (JQ q β) n T ≠ .z) :
    2 ^ n ≤ gsum (fun g => gsum (fun j => sv (a g) j q n) 3) r := by
  rw [← bsum_one n]
  have e1 : bsum n (fun β => gsum (fun g => gsum (fun j => ind (!Nat.beq (St (JQ q β) (a g) j n) 2)) 3) r)
      = gsum (fun g => gsum (fun j => sv (a g) j q n) 3) r := by
    rw [bsum_gsum n (fun g β => gsum (fun j => ind (!Nat.beq (St (JQ q β) (a g) j n) 2)) 3) r]
    exact gsum_congr _ _ r (fun g _ => bsum_gsum n (fun j β => ind (!Nat.beq (St (JQ q β) (a g) j n) 2)) 3)
  rw [← e1]
  exact bsum_le n _ _ (fun β => coverJ T h a r n ha hC (JQ q β) (hT β))

theorem win (F : Nat → Nat) (c m n : Nat) (h : c + m ≤ n) : gsum (fun y => F (c + y)) m ≤ gsum F n := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  refine Nat.le_trans ?_ (gs_pre F (c + m) k)
  rw [← gs_shift F c m]
  exact Nat.le_add_right _ _

theorem pre_le (F : Nat → Nat) (m n : Nat) (h : m ≤ n) : gsum F m ≤ gsum F n := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]; exact gs_pre F m k

/-- the block sum: x, m + y, 2m + w, 3m + u with x, y, w, u < m. -/
def Bk (m : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Nat :=
  gsum (fun x => gsum (fun y => gsum (fun w => gsum (fun u => F x (m + y) (m + m + w) (m + m + m + u)) m) m) m) m

theorem Bk_gsum (m r : Nat) (P : Nat → Nat → Nat → Nat → Nat → Nat) :
    Bk m (fun x y w u => gsum (fun g => P g x y w u) r) = gsum (fun g => Bk m (P g)) r := by
  unfold Bk
  rw [gsum_congr _ (fun x => gsum (fun g => gsum (fun y => gsum (fun w => gsum (fun u =>
      P g x (m + y) (m + m + w) (m + m + m + u)) m) m) m) r) m (fun x _ => by
    rw [gsum_congr _ (fun y => gsum (fun g => gsum (fun w => gsum (fun u =>
        P g x (m + y) (m + m + w) (m + m + m + u)) m) m) r) m (fun y _ => by
      rw [gsum_congr _ (fun w => gsum (fun g => gsum (fun u =>
          P g x (m + y) (m + m + w) (m + m + m + u)) m) r) m (fun w _ =>
        gs_swap (fun u g => P g x (m + y) (m + m + w) (m + m + m + u)) r m)]
      exact gs_swap (fun w g => gsum (fun u => P g x (m + y) (m + m + w) (m + m + m + u)) m) r m)]
    exact gs_swap (fun y g => gsum (fun w => gsum (fun u => P g x (m + y) (m + m + w) (m + m + m + u)) m) m) r m)]
  exact gs_swap (fun x g => gsum (fun y => gsum (fun w => gsum (fun u => P g x (m + y) (m + m + w) (m + m + m + u)) m) m) m) r m

theorem Bk_le (m : Nat) (F G : Nat → Nat → Nat → Nat → Nat)
    (h : ∀ x y w u, x < m → y < m → w < m → u < m → F x (m + y) (m + m + w) (m + m + m + u) ≤ G x (m + y) (m + m + w) (m + m + m + u)) :
    Bk m F ≤ Bk m G :=
  gs_le _ _ m (fun x hx => gs_le _ _ m (fun y hy => gs_le _ _ m (fun w hw => gs_le _ _ m (fun u hu => h x y w u hx hy hw hu))))

theorem Bk_const (m c : Nat) : Bk m (fun _ _ _ _ => c) = m * m * m * m * c := by
  unfold Bk
  rw [gsum_congr _ (fun _ => m * m * m * c) m (fun x _ => by
    rw [gsum_congr _ (fun _ => m * m * c) m (fun y _ => by
      rw [gsum_congr _ (fun _ => m * c) m (fun w _ => LibAccHashCnt.gsum_const c m), LibAccHashCnt.gsum_const]
      lib_nat), LibAccHashCnt.gsum_const]
    lib_nat), LibAccHashCnt.gsum_const]
  lib_nat

theorem lt_add (m a b : Nat) (h : b < m) : a + b < a + m := Nat.add_lt_add_left h a

theorem blk_dst (m x y w u : Nat) (hx : x < m) (hy : y < m) (hw : w < m) :
    LibAccB3Gate.dst x (m + y) (m + m + w) (m + m + m + u) = true := by
  have a1 : x < m + y := Nat.lt_of_lt_of_le hx (Nat.le_add_right m y)
  have a2 : m + y < m + m + w := Nat.lt_of_lt_of_le (lt_add m m y hy) (Nat.le_add_right (m + m) w)
  have a3 : m + m + w < m + m + m + u := Nat.lt_of_lt_of_le (lt_add m (m + m) w hw) (Nat.le_add_right (m + m + m) u)
  have b13 := Nat.lt_trans a1 a2
  have b24 := Nat.lt_trans a2 a3
  have b14 := Nat.lt_trans b13 a3
  unfold LibAccB3Gate.dst
  rw [bne _ _ (Nat.ne_of_lt a1), bne _ _ (Nat.ne_of_lt b13), bne _ _ (Nat.ne_of_lt b14), bne _ _ (Nat.ne_of_lt a2),
    bne _ _ (Nat.ne_of_lt b24), bne _ _ (Nat.ne_of_lt a3)]
  rfl

def FQ (a : Nat → Nat) (j n x y w u : Nat) : Nat := ind (LibAccB3Gate.dst x y w u) * sv a j (LibAccB3Nz.q4 x y w u) n

/-- one gate, one j: the block sum is at most the all-quadruple sum SV4. -/
theorem Bk_sv (a : Nat → Nat) (j n m : Nat) (hm : m + m + m + m ≤ n) :
    Bk m (fun x y w u => sv a j (LibAccB3Nz.q4 x y w u) n) ≤ LibAccB3Gate.SV4 a j n := by
  have e : Bk m (fun x y w u => sv a j (LibAccB3Nz.q4 x y w u) n) ≤ Bk m (FQ a j n) := Bk_le m _ _ (fun x y w u hx hy hw _ => by
    show _ ≤ ind (LibAccB3Gate.dst x (m + y) (m + m + w) (m + m + m + u)) * _
    rw [blk_dst m x y w u hx hy hw]
    exact Nat.le_of_eq (Nat.one_mul _).symm)
  refine Nat.le_trans e ?_
  have h1 : m ≤ n := Nat.le_trans (Nat.le_add_right m m) (Nat.le_trans (Nat.le_add_right (m + m) m) (Nat.le_trans (Nat.le_add_right (m + m + m) m) hm))
  have h2 : m + m ≤ n := Nat.le_trans (Nat.le_add_right (m + m) m) (Nat.le_trans (Nat.le_add_right (m + m + m) m) hm)
  have h3 : m + m + m ≤ n := Nat.le_trans (Nat.le_add_right (m + m + m) m) hm
  unfold Bk LibAccB3Gate.SV4 LibAccB3Gate.G4
  refine Nat.le_trans (gs_le _ _ m (fun x _ => ?_)) (pre_le _ m n h1)
  exact Nat.le_trans (gs_le _ _ m (fun y _ => Nat.le_trans (gs_le _ _ m (fun w _ => win (FQ a j n x (m + y) (m + m + w)) (m + m + m) m n hm))
      (win (fun w' => gsum (FQ a j n x (m + y) w') n) (m + m) m n h3)))
    (win (fun y' => gsum (fun w' => gsum (FQ a j n x y' w') n) n) m m n h2)

theorem sum3 (f : Nat → Nat) : gsum f 3 = f 0 + f 1 + f 2 := by
  show 0 + f 0 + f 1 + f 2 = _
  rw [Nat.zero_add]

/-- one gate: all three Fourier indices together. -/
theorem gate_blk (a : Nat → Nat) (ha : ∀ i, a i < 6) (n m : Nat) (hm : m + m + m + m ≤ n) :
    gsum (fun j => Bk m (fun x y w u => sv a j (LibAccB3Nz.q4 x y w u) n)) 3 ≤ 2 * (16 * 4 * 75) * S a n * 2 ^ n := by
  rw [sum3]
  have b0 := Nat.le_trans (Bk_sv a 0 n m hm) (Nat.le_of_eq (LibAccB3Gate.gate4_j0 a n))
  have b1 := Nat.le_trans (Bk_sv a 1 n m hm) (LibAccB3Gate.gate4 a ha 1 (Or.inl rfl) n)
  have b2 := Nat.le_trans (Bk_sv a 2 n m hm) (LibAccB3Gate.gate4 a ha 2 (Or.inr rfl) n)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add b0 b1) b2) (Nat.le_of_eq ?_)
  generalize S a n = s; generalize 2 ^ n = P; generalize (16 : Nat) = A; generalize (4 : Nat) = B
  generalize (75 : Nat) = C; lib_nat

/-- **Q3: an XOR-of-MOD_6 circuit computing the third count bit b3 has at least m^4 / 9600 wires
    whenever 4m inputs are available.** -/
theorem main_b3 (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n m : Nat) (ha : ∀ g i, a g i < 6)
    (hm : m + m + m + m ≤ n)
    (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = LibAccB3Nz.b3f (cntB y n)) :
    m * m * m * m ≤ 2 * (16 * 4 * 75) * wiresM a r n := by
  have hu4 : ∀ u, u < m → m + m + m + u < n := fun u hu => Nat.lt_of_lt_of_le (lt_add m (m + m + m) u hu) hm
  have h3 : m + m + m ≤ n := Nat.le_trans (Nat.le_add_right (m + m + m) m) hm
  have h2 : m + m ≤ n := Nat.le_trans (Nat.le_add_right (m + m) m) h3
  have big : Bk m (fun _ _ _ _ => 2 ^ n)
      ≤ Bk m (fun x y w u => gsum (fun g => gsum (fun j => sv (a g) j (LibAccB3Nz.q4 x y w u) n) 3) r) :=
    Bk_le m _ _ (fun x y w u hx hy hw hu => by
      obtain ⟨d1, d2, d3, d4, d5, d6⟩ := LibAccB3Gate.dst_ne _ _ _ _ (blk_dst m x y w u hx hy hw)
      exact cover4 (fun z => LibAccB3Nz.b3f (cntB z n)) h a r n ha hC _ (fun β =>
        LibAccB3Nz.b3_nz x (m + y) (m + m + w) (m + m + m + u) n β
          (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_add_right m m) h2))
          (Nat.lt_of_lt_of_le (lt_add m m y hy) h2) (Nat.lt_of_lt_of_le (lt_add m (m + m) w hw) h3) (hu4 u hu)
          d1 d2 d3 d4 d5 d6))
  rw [Bk_const, Bk_gsum m r (fun g x y w u => gsum (fun j => sv (a g) j (LibAccB3Nz.q4 x y w u) n) 3)] at big
  have per : gsum (fun g => Bk m (fun x y w u => gsum (fun j => sv (a g) j (LibAccB3Nz.q4 x y w u) n) 3)) r
      ≤ gsum (fun g => 2 * (16 * 4 * 75) * S (a g) n * 2 ^ n) r :=
    gs_le _ _ r (fun g _ => by
      rw [Bk_gsum m 3 (fun j x y w u => sv (a g) j (LibAccB3Nz.q4 x y w u) n)]
      exact gate_blk (a g) (ha g) n m hm)
  have tot : gsum (fun g => 2 * (16 * 4 * 75) * S (a g) n * 2 ^ n) r = 2 * (16 * 4 * 75) * wiresM a r n * 2 ^ n := by
    rw [gs_mulr (fun g => 2 * (16 * 4 * 75) * S (a g) n) (2 ^ n) r, gs_mull (fun g => S (a g) n) (2 * (16 * 4 * 75)) r]
    rfl
  have fin := Nat.le_trans big (Nat.le_trans per (Nat.le_of_eq tot))
  have fin' : 2 ^ n * (m * m * m * m) ≤ 2 ^ n * (2 * (16 * 4 * 75) * wiresM a r n) := by
    rw [Nat.mul_comm (2 ^ n), Nat.mul_comm (2 ^ n)]; exact fin
  exact Nat.le_of_mul_le_mul_left fin' (gs_pos n)

end LibAccB3Main

#print axioms LibAccB3Main.coverJ
#print axioms LibAccB3Main.cover4
#print axioms LibAccB3Main.win
#print axioms LibAccB3Main.pre_le
#print axioms LibAccB3Main.Bk
#print axioms LibAccB3Main.Bk_gsum
#print axioms LibAccB3Main.Bk_le
#print axioms LibAccB3Main.Bk_const
#print axioms LibAccB3Main.lt_add
#print axioms LibAccB3Main.blk_dst
#print axioms LibAccB3Main.FQ
#print axioms LibAccB3Main.Bk_sv
#print axioms LibAccB3Main.sum3
#print axioms LibAccB3Main.gate_blk
#print axioms LibAccB3Main.main_b3
