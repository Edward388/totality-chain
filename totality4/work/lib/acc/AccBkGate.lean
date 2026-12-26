/-
  lib/acc/AccBkGate.lean — T46 shared library, P vs NP cell 5' (round 971, W66deg D2b). **One MOD_6 gate keeps few
  (block tuple, beta) pairs alive, for tuples of any length.** EL a L (survival pattern: every position of L in the
  support, at most one of weight 0 mod 3) is 0 only when kill1 or kill2 applies (EL_wit), so for a repetition-free
  list L below n: sv * 2^N3 <= 2^n (2 + N3) 2^|L| EL (tup_pt). TB m d sums over block tuples (head m d + x, x < m;
  Good: repetition-free, length d, entries below m d; TB_le, TB_add, TB_mulL, TB_const, TB_gsum). PI_bd: the
  all-nonzero-mod-3 sum is at most N3^d; EL_bd: TB m (e+1) EL <= (e+1) S (N3+1)^e. With poly_exp: gateB:
  TB m (e+1) sv <= 2^n Kc e S for Fourier index 1, 2 (Kc e = 2^(e+2) (e+1)^(e+2)), and gateB0: index 0 gives 0 for
  length >= 2. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Gate
import lib.acc.AccBkNz
import lib.acc.AccPolyExp
import lib.acc.AccB3Main
namespace LibAccBkGate
set_option autoImplicit false
open LibAccF4
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccSurvQ (sv kap Hc)
open LibAccSurvGate (nz3 N3 half_tab)
open LibAccBkNz (memL ndL)

def i3 (a : Nat → Nat) (p : Nat) : Nat := ind (nz3 (a p))
def s3 (a : Nat → Nat) (p : Nat) : Nat := ind (!Nat.beq (a p) 0 && !nz3 (a p))

def PI (a : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: L => i3 a p * PI a L

/-- survival pattern: all in the support, at most one position with weight 0 mod 3. -/
def EL (a : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: L => i3 a p * EL a L + s3 a p * PI a L

theorem mem_head (p : Nat) (L : List Nat) : memL (p :: L) p = true := by
  show (Nat.beq p p || memL L p) = true; rw [LibMod.beq_self]; rfl

theorem mem_tail (p r : Nat) (L : List Nat) (h : memL L r = true) : memL (p :: L) r = true := by
  show (Nat.beq r p || memL L r) = true; rw [h, Bool.or_true]

theorem ind_zero (b : Bool) (h : ind b = 0) : b = false := by
  cases b
  · rfl
  · exact Nat.noConfusion h

theorem mul_zero_cases (x y : Nat) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  cases x with
  | zero => exact .inl rfl
  | succ x => cases y with
    | zero => exact .inr rfl
    | succ y =>
      have e : (x + 1) * (y + 1) = (x + 1) * y + x + 1 := by lib_nat
      rw [e] at h; exact Nat.noConfusion h

theorem PI_wit (a : Nat → Nat) : ∀ (L : List Nat), PI a L = 0 → ∃ r, memL L r = true ∧ nz3 (a r) = false
  | [], h => Nat.noConfusion h
  | p :: L, h => by
    rcases mul_zero_cases _ _ h with h1 | h1
    · exact ⟨p, mem_head p L, ind_zero _ h1⟩
    · obtain ⟨r, hr, hz⟩ := PI_wit a L h1
      exact ⟨r, mem_tail p r L hr, hz⟩

/-- E = 0 gives a zero weight in L or two distinct positions with weight 0 mod 3. -/
theorem EL_wit (a : Nat → Nat) : ∀ (L : List Nat), ndL L → EL a L = 0 →
    (∃ r, memL L r = true ∧ Nat.beq (a r) 0 = true) ∨
    (∃ r r', r ≠ r' ∧ memL L r = true ∧ memL L r' = true ∧ nz3 (a r) = false ∧ nz3 (a r') = false)
  | [], _, h => Nat.noConfusion h
  | p :: L, hnd, h => by
    have h' : i3 a p * EL a L + s3 a p * PI a L = 0 := h
    have hA : i3 a p * EL a L = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h'))
    have hB : s3 a p * PI a L = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h'))
    cases e0 : Nat.beq (a p) 0
    · cases e3 : nz3 (a p)
      · -- weight 3: s3 = 1, so PI L = 0
        have hs : s3 a p = 1 := by unfold s3; rw [e0, e3]; rfl
        rw [hs, Nat.one_mul] at hB
        obtain ⟨r, hr, hz⟩ := PI_wit a L hB
        cases er : Nat.beq (a r) 0
        · refine .inr ⟨p, r, fun e => ?_, mem_head p L, mem_tail p r L hr, e3, hz⟩
          rw [← e] at hr; rw [hnd.1] at hr; exact Bool.noConfusion hr
        · exact .inl ⟨r, mem_tail p r L hr, er⟩
      · have hi : i3 a p = 1 := by unfold i3; rw [e3]; rfl
        rw [hi, Nat.one_mul] at hA
        rcases EL_wit a L hnd.2 hA with ⟨r, hr, hz⟩ | ⟨r, r', hne, hr, hr', hz, hz'⟩
        · exact .inl ⟨r, mem_tail p r L hr, hz⟩
        · exact .inr ⟨r, r', hne, mem_tail p r L hr, mem_tail p r' L hr', hz, hz'⟩
    · exact .inl ⟨p, mem_head p L, e0⟩

theorem memL_sum : ∀ (L : List Nat) (n : Nat), gsum (fun i => ind (memL L i)) n ≤ L.length
  | [], n => by
    show gsum (fun _ => ind false) n ≤ 0
    exact Nat.le_of_eq (zs n)
  | p :: L, n => by
    have pt : ∀ i, ind (memL (p :: L) i) ≤ ind (Nat.beq p i) + ind (memL L i) := fun i => by
      show ind (Nat.beq i p || memL L i) ≤ _
      rw [LibAccW66Final.beq_sym i p]
      cases Nat.beq p i <;> cases memL L i <;> decide
    refine Nat.le_trans (LibAccW66Cube.gs_le2 _ _ n (fun i _ => pt i)) ?_
    rw [LibAccW66Cube.gs_add]
    refine Nat.le_trans (Nat.add_le_add (LibAccW66Final.beq_sum_le p n) (memL_sum L n)) (Nat.le_of_eq ?_)
    show 1 + L.length = L.length + 1
    exact Nat.add_comm _ _
where
  zs : ∀ n, gsum (fun _ => ind false) n = 0
    | 0 => rfl
    | n + 1 => by show gsum (fun _ => ind false) n + 0 = 0; rw [zs n]

/-- **One tuple.** -/
theorem tup_pt (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (n : Nat) (L : List Nat)
    (hnd : ndL L) (hlt : ∀ p, memL L p = true → p < n) :
    sv a j (memL L) n * 2 ^ (N3 a n) ≤ 2 ^ n * (2 + N3 a n) * 2 ^ L.length * EL a L := by
  cases hE : EL a L
  · rcases EL_wit a L hnd hE with ⟨r, hr, hz⟩ | ⟨r, r', hne, hr, hr', hz, hz'⟩
    · rw [LibAccB3Gate.kill1 a j (memL L) r n (hlt r hr) hr hz, Nat.zero_mul, Nat.mul_zero]; exact Nat.le_refl 0
    · rw [LibAccB3Gate.kill2 a ha j hj (memL L) r r' n hne (hlt r hr) (hlt r' hr') hr hr' hz hz', Nat.zero_mul, Nat.mul_zero]
      exact Nat.le_refl 0
  · have h1 : N3 a n ≤ Hc a j (memL L) n + L.length :=
      Nat.le_trans (LibAccB3Gate.n3_le a ha j hj (memL L) n) (Nat.add_le_add_left (memL_sum L n) _)
    have h2 : 2 ^ (N3 a n) ≤ 2 ^ (Hc a j (memL L) n) * 2 ^ L.length := by
      rw [LibAccB3Gate.pw2_add]; exact LibAccB3Gate.pw_mono _ _ h1
    have h3 := LibAccB3Gate.svH a j (memL L) n
    have hc : Hc a j (memL L) n ≤ N3 a n := hc_le a ha j hj (memL L) n
    have s1 : sv a j (memL L) n * 2 ^ (N3 a n) ≤ sv a j (memL L) n * 2 ^ (Hc a j (memL L) n) * 2 ^ L.length := by
      have e : sv a j (memL L) n * 2 ^ (Hc a j (memL L) n) * 2 ^ L.length
          = sv a j (memL L) n * (2 ^ (Hc a j (memL L) n) * 2 ^ L.length) := by
        generalize sv a j (memL L) n = s; generalize 2 ^ (Hc a j (memL L) n) = p; generalize 2 ^ L.length = t; lib_nat
      rw [e]; exact Nat.mul_le_mul_left _ h2
    refine Nat.le_trans s1 (Nat.le_trans (Nat.mul_le_mul_right _ h3) ?_)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc 2))) ?_
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _)))
where
  hc_le (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (q : Nat → Bool) (n : Nat) :
      Hc a j q n ≤ N3 a n := by
    unfold Hc N3
    refine LibAccW66Cube.gs_le2 _ _ n (fun i _ => ?_)
    show ind (xor (kap a j q i false) (kap a j q i true)) ≤ ind (nz3 (a i))
    cases hq : q i
    · rw [LibAccB3Gate.kap_out a j q i false hq, LibAccB3Gate.kap_out a j q i true hq]
      show ind (xor (beqF (pw 1) (pw (2 * j * a i))) (beqF (pw 2) (pw (2 * j * a i)))) ≤ _
      rw [half_tab j (a i) hj (ha i)]; exact Nat.le_refl _
    · rw [LibAccB3Gate.kap_in a j q i false hq, LibAccB3Gate.kap_in a j q i true hq]
      cases beqF (pw 0) (pw (2 * j * a i)) <;> exact Nat.zero_le _

/-- sum over block tuples: head in block d (positions m d + x, x < m), tail in blocks below. -/
def TB (m : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, F => F []
  | d + 1, F => gsum (fun x => TB m d (fun L => F ((m * d + x) :: L))) m

def Good (m d : Nat) (L : List Nat) : Prop := ndL L ∧ L.length = d ∧ ∀ p, memL L p = true → p < m * d

theorem memL_false (L : List Nat) (B h : Nat) (hL : ∀ p, memL L p = true → p < B) (hh : B ≤ h) : memL L h = false := by
  cases e : memL L h
  · rfl
  · exact absurd (hL h e) (Nat.not_lt_of_ge hh)

theorem TB_le (m : Nat) : ∀ (d : Nat) (F G : List Nat → Nat), (∀ L, Good m d L → F L ≤ G L) → TB m d F ≤ TB m d G
  | 0, F, G, h => h [] ⟨trivial, rfl, fun p hp => Bool.noConfusion hp⟩
  | d + 1, F, G, h => LibAccW66Cube.gs_le2 _ _ m (fun x hx => TB_le m d _ _ (fun L ⟨hnd, hlen, hlt⟩ => h _ (by
      refine ⟨⟨memL_false L (m * d) _ hlt (Nat.le_add_right _ _), hnd⟩, by rw [List.length_cons, hlen], fun p hp => ?_⟩
      have hp' : (Nat.beq p (m * d + x) || memL L p) = true := hp
      cases e : Nat.beq p (m * d + x)
      · rw [e] at hp'
        exact Nat.lt_of_lt_of_le (hlt p hp') (Nat.le_add_right _ _)
      · rw [Nat.eq_of_beq_eq_true e]
        exact Nat.add_lt_add_left hx (m * d))))

theorem TB_add (m : Nat) : ∀ (d : Nat) (F G : List Nat → Nat), TB m d (fun L => F L + G L) = TB m d F + TB m d G
  | 0, _, _ => rfl
  | d + 1, F, G => by
    show gsum (fun x => TB m d (fun L => F ((m * d + x) :: L) + G ((m * d + x) :: L))) m
      = gsum (fun x => TB m d (fun L => F ((m * d + x) :: L))) m + gsum (fun x => TB m d (fun L => G ((m * d + x) :: L))) m
    rw [← LibAccW66Cube.gs_add]
    exact LibAccW66Cube.gs_eq _ _ m (fun x _ => TB_add m d _ _)

theorem TB_mulL (m : Nat) : ∀ (d c : Nat) (F : List Nat → Nat), TB m d (fun L => c * F L) = c * TB m d F
  | 0, _, _ => rfl
  | d + 1, c, F => by
    show gsum (fun x => TB m d (fun L => c * F ((m * d + x) :: L))) m = c * gsum (fun x => TB m d (fun L => F ((m * d + x) :: L))) m
    rw [← LibAccW66Cube.gs_mulL]
    exact LibAccW66Cube.gs_eq _ _ m (fun x _ => TB_mulL m d c _)

theorem TB_const (m : Nat) : ∀ (d c : Nat), TB m d (fun _ => c) = m ^ d * c
  | 0, c => (Nat.one_mul c).symm
  | d + 1, c => by
    show gsum (fun x => TB m d (fun _ => c)) m = m ^ d * m * c
    rw [LibAccW66Cube.gs_eq _ (fun _ => m ^ d * c) m (fun x _ => TB_const m d c), LibAccHashCnt.gsum_const]
    generalize m ^ d = p; lib_nat

theorem TB_gsum (m r : Nat) : ∀ (d : Nat) (P : Nat → List Nat → Nat),
    TB m d (fun L => gsum (fun g => P g L) r) = gsum (fun g => TB m d (P g)) r
  | 0, _ => rfl
  | d + 1, P => by
    show gsum (fun x => TB m d (fun L => gsum (fun g => P g ((m * d + x) :: L)) r)) m
      = gsum (fun g => gsum (fun x => TB m d (fun L => P g ((m * d + x) :: L))) m) r
    rw [LibAccW66Cube.gs_eq _ (fun x => gsum (fun g => TB m d (fun L => P g ((m * d + x) :: L))) r) m
      (fun x _ => TB_gsum m r d (fun g L => P g ((m * d + x) :: L)))]
    exact LibAccW65Sum.gs_swap (fun x g => TB m d (fun L => P g ((m * d + x) :: L))) r m

theorem blk_i3 (a : Nat → Nat) (m d n : Nat) (h : m * d + m ≤ n) : gsum (fun x => i3 a (m * d + x)) m ≤ N3 a n :=
  LibAccB3Main.win (i3 a) (m * d) m n h

theorem s3_le (a : Nat → Nat) (p : Nat) : s3 a p ≤ ind (!Nat.beq (a p) 0) := by
  unfold s3; cases Nat.beq (a p) 0 <;> cases nz3 (a p) <;> decide

theorem i3_s3 (a : Nat → Nat) (p : Nat) : i3 a p + s3 a p ≤ ind (!Nat.beq (a p) 0) := by
  unfold i3 s3
  cases h0 : Nat.beq (a p) 0 <;> cases h3 : nz3 (a p)
  · decide
  · decide
  · decide
  · rw [LibAccSurvGate.nz3_ne _ h3] at h0; exact Bool.noConfusion h0

theorem blk_s (a : Nat → Nat) (m d n : Nat) (h : m * d + m ≤ n) (f : Nat → Nat) (hf : ∀ p, f p ≤ ind (!Nat.beq (a p) 0)) :
    gsum (fun x => f (m * d + x)) m ≤ LibAccW65Sum.S a n :=
  Nat.le_trans (LibAccW66Cube.gs_le2 _ _ m (fun x _ => hf (m * d + x))) (LibAccB3Main.win (fun p => ind (!Nat.beq (a p) 0)) (m * d) m n h)

theorem md_le (m d n : Nat) (h : m * (d + 1) ≤ n) : m * d + m ≤ n := h

theorem PI_bd (a : Nat → Nat) (m n : Nat) : ∀ d, m * d ≤ n → TB m d (PI a) ≤ N3 a n ^ d
  | 0, _ => Nat.le_refl 1
  | d + 1, h => by
    show gsum (fun x => TB m d (fun L => i3 a (m * d + x) * PI a L)) m ≤ N3 a n ^ d * N3 a n
    rw [LibAccW66Cube.gs_eq _ (fun x => i3 a (m * d + x) * TB m d (PI a)) m (fun x _ => TB_mulL m d _ _),
      LibAccW66Cube.gs_mulR (fun x => i3 a (m * d + x)) (TB m d (PI a)) m]
    have ih := PI_bd a m n d (Nat.le_trans (Nat.le_add_right _ _) (md_le m d n h))
    rw [Nat.mul_comm (N3 a n ^ d)]
    exact Nat.mul_le_mul (blk_i3 a m d n (md_le m d n h)) ih

/-- **The survival-pattern sum over block tuples of length e + 1.** -/
theorem EL_bd (a : Nat → Nat) (m n : Nat) : ∀ e, m * (e + 1) ≤ n →
    TB m (e + 1) (EL a) ≤ (e + 1) * LibAccW65Sum.S a n * (N3 a n + 1) ^ e
  | 0, h => by
    show gsum (fun x => TB m 0 (fun L => i3 a (m * 0 + x) * EL a L + s3 a (m * 0 + x) * PI a L)) m ≤ _
    show gsum (fun x => i3 a (m * 0 + x) * 1 + s3 a (m * 0 + x) * 1) m ≤ 1 * LibAccW65Sum.S a n * 1
    rw [Nat.mul_one, Nat.one_mul]
    exact blk_s a m 0 n h (fun p => i3 a p * 1 + s3 a p * 1) (fun p => by rw [Nat.mul_one, Nat.mul_one]; exact i3_s3 a p)
  | e + 1, h => by
    show gsum (fun x => TB m (e + 1) (fun L => i3 a (m * (e + 1) + x) * EL a L + s3 a (m * (e + 1) + x) * PI a L)) m ≤ _
    rw [LibAccW66Cube.gs_eq _ (fun x => i3 a (m * (e + 1) + x) * TB m (e + 1) (EL a) + s3 a (m * (e + 1) + x) * TB m (e + 1) (PI a)) m
      (fun x _ => by rw [TB_add, TB_mulL, TB_mulL]), LibAccW66Cube.gs_add,
      LibAccW66Cube.gs_mulR (fun x => i3 a (m * (e + 1) + x)), LibAccW66Cube.gs_mulR (fun x => s3 a (m * (e + 1) + x))]
    have hm := md_le m (e + 1) n h
    have hm' : m * (e + 1) ≤ n := Nat.le_trans (Nat.le_add_right _ _) hm
    have q1 := Nat.mul_le_mul (blk_i3 a m (e + 1) n hm) (EL_bd a m n e hm')
    have q2 := Nat.mul_le_mul (blk_s a m (e + 1) n hm (s3 a) (s3_le a)) (PI_bd a m n (e + 1) hm')
    refine Nat.le_trans (Nat.add_le_add q1 q2) ?_
    have hP : N3 a n ^ (e + 1) ≤ (N3 a n + 1) ^ (e + 1) := LibAccPolyExp.pw_mono_base _ _ _ (Nat.le_succ _)
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hP) _) ?_
    show N3 a n * ((e + 1) * LibAccW65Sum.S a n * (N3 a n + 1) ^ e) + LibAccW65Sum.S a n * ((N3 a n + 1) ^ e * (N3 a n + 1)) ≤ (e + 1 + 1) * LibAccW65Sum.S a n * ((N3 a n + 1) ^ e * (N3 a n + 1))
    generalize (N3 a n + 1) ^ e = P; generalize LibAccW65Sum.S a n = s; generalize N3 a n = N
    have : N * ((e + 1) * s * P) + s * (P * (N + 1)) + ((e + 1) * s * P) = (e + 1 + 1) * s * (P * (N + 1)) := by lib_nat
    rw [← this]; exact Nat.le_add_right _ _

theorem TB_mulR (m d c : Nat) (F : List Nat → Nat) : TB m d (fun L => F L * c) = TB m d F * c := by
  rw [Nat.mul_comm (TB m d F) c, ← TB_mulL m d c F]
  exact TB_eq m d _ _ (fun L _ => Nat.mul_comm _ _)
where
  TB_eq (m : Nat) : ∀ (d : Nat) (F G : List Nat → Nat), (∀ L, Good m d L → F L = G L) → TB m d F = TB m d G :=
    fun d F G h => Nat.le_antisymm (TB_le m d F G (fun L hL => Nat.le_of_eq (h L hL)))
      (TB_le m d G F (fun L hL => Nat.le_of_eq (h L hL).symm))

def Kc (e : Nat) : Nat := 2 ^ (e + 1) * 2 * ((e + 1) * (e + 1) ^ (e + 1))

/-- **One gate, Fourier index 1 or 2, block tuples of length e + 1.** -/
theorem gateB (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (m n e : Nat) (hm : m * (e + 1) ≤ n) :
    TB m (e + 1) (fun L => sv a j (memL L) n) ≤ 2 ^ n * Kc e * LibAccW65Sum.S a n := by
  have s1 : TB m (e + 1) (fun L => sv a j (memL L) n) * 2 ^ (N3 a n)
      ≤ (2 ^ n * (2 + N3 a n) * 2 ^ (e + 1)) * TB m (e + 1) (EL a) := by
    rw [← TB_mulR, ← TB_mulL]
    refine TB_le m (e + 1) _ _ (fun L ⟨hnd, hlen, hlt⟩ => ?_)
    have t := tup_pt a ha j hj n L hnd (fun p hp => Nat.lt_of_lt_of_le (hlt p hp) hm)
    rw [hlen] at t; exact t
  have s2 := Nat.le_trans s1 (Nat.mul_le_mul_left _ (EL_bd a m n e hm))
  have pe := LibAccPolyExp.poly_exp (e + 1) (Nat.succ_pos e) (N3 a n + 1)
  have s3 : (2 + N3 a n) * (N3 a n + 1) ^ e ≤ (N3 a n + 1 + 1) ^ (e + 1) := by
    show (2 + N3 a n) * (N3 a n + 1) ^ e ≤ (N3 a n + 1 + 1) ^ e * (N3 a n + 1 + 1)
    have hb : (N3 a n + 1) ^ e ≤ (N3 a n + 1 + 1) ^ e := LibAccPolyExp.pw_mono_base _ _ _ (Nat.le_succ _)
    rw [Nat.mul_comm (2 + N3 a n)]
    exact Nat.mul_le_mul hb (Nat.le_of_eq (by lib_nat))
  have s4 : 2 ^ n * (2 + N3 a n) * 2 ^ (e + 1) * ((e + 1) * LibAccW65Sum.S a n * (N3 a n + 1) ^ e)
      ≤ 2 ^ n * Kc e * LibAccW65Sum.S a n * 2 ^ (N3 a n) := by
    have e1 : 2 ^ n * (2 + N3 a n) * 2 ^ (e + 1) * ((e + 1) * LibAccW65Sum.S a n * (N3 a n + 1) ^ e)
        = 2 ^ n * 2 ^ (e + 1) * (e + 1) * LibAccW65Sum.S a n * ((2 + N3 a n) * (N3 a n + 1) ^ e) := by
      generalize 2 ^ n = P; generalize 2 ^ (e + 1) = Q; generalize LibAccW65Sum.S a n = s
      generalize (N3 a n + 1) ^ e = R; generalize N3 a n = N; lib_nat
    rw [e1]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans s3 pe)) (Nat.le_of_eq ?_)
    unfold Kc
    show 2 ^ n * 2 ^ (e + 1) * (e + 1) * LibAccW65Sum.S a n * ((e + 1) ^ (e + 1) * (2 ^ N3 a n * 2))
      = 2 ^ n * (2 ^ (e + 1) * 2 * ((e + 1) * (e + 1) ^ (e + 1))) * LibAccW65Sum.S a n * 2 ^ N3 a n
    generalize 2 ^ n = P; generalize 2 ^ (e + 1) = Q; generalize LibAccW65Sum.S a n = s
    generalize (e + 1) ^ (e + 1) = R; generalize 2 ^ N3 a n = T; lib_nat
  have s5 := Nat.le_trans s2 s4
  have s6 : 2 ^ (N3 a n) * TB m (e + 1) (fun L => sv a j (memL L) n) ≤ 2 ^ (N3 a n) * (2 ^ n * Kc e * LibAccW65Sum.S a n) := by
    rw [Nat.mul_comm (2 ^ (N3 a n)), Nat.mul_comm (2 ^ (N3 a n))]; exact s5
  exact Nat.le_of_mul_le_mul_left s6 (LibAccW65Sum.gs_pos _)

/-- Fourier index 0: two distinct zero positions kill the gate. -/
theorem gateB0 (a : Nat → Nat) (m n e : Nat) (hm : m * (e + 2) ≤ n) :
    TB m (e + 2) (fun L => sv a 0 (memL L) n) = 0 := by
  have z : TB m (e + 2) (fun L => sv a 0 (memL L) n) ≤ TB m (e + 2) (fun _ => 0) :=
    TB_le m (e + 2) _ _ (fun L ⟨hnd, hlen, hlt⟩ => by
      cases L with
      | nil => exact absurd hlen (fun h => Nat.noConfusion h)
      | cons p L1 =>
      cases L1 with
      | nil => exact absurd hlen (fun h => Nat.noConfusion (Nat.succ.inj h))
      | cons r L' =>
        have hpr : p ≠ r := fun e => by
          have h1 := hnd.1
          rw [e] at h1
          have h2 : memL (r :: L') r = true := mem_head r L'
          rw [h2] at h1; exact Bool.noConfusion h1
        have qp : memL (p :: r :: L') p = true := mem_head p (r :: L')
        have qr : memL (p :: r :: L') r = true := mem_tail p r (r :: L') (mem_head r L')
        have hpn : p < n := Nat.lt_of_lt_of_le (hlt p qp) hm
        have hrn : r < n := Nat.lt_of_lt_of_le (hlt r qr) hm
        have k : ∀ (q : Nat) (b : Bool), memL (p :: r :: L') q = true → kap a 0 (memL (p :: r :: L')) q b = true :=
          fun q b hq => by rw [LibAccB3Gate.kap_in a 0 _ q b hq, Nat.mul_zero, Nat.zero_mul]; rfl
        have sz : sv a 0 (memL (p :: r :: L')) n = 0 := by
          match Nat.lt_or_ge p r with
          | .inl hl => exact LibAccSurvQ.sv_zero a 0 _ n (LibAccSurvQ.dead_two a 0 _ p r n hl hrn (k p false qp) (k p true qp) (k r false qr) (k r true qr))
          | .inr hg =>
            have hl : r < p := Nat.lt_of_le_of_ne hg (fun e => hpr e.symm)
            exact LibAccSurvQ.sv_zero a 0 _ n (LibAccSurvQ.dead_two a 0 _ r p n hl hpn (k r false qr) (k r true qr) (k p false qp) (k p true qp))
        rw [sz]; exact Nat.le_refl 0)
  rw [TB_const, Nat.mul_zero] at z
  exact Nat.eq_zero_of_le_zero z

end LibAccBkGate

#print axioms LibAccBkGate.i3
#print axioms LibAccBkGate.s3
#print axioms LibAccBkGate.PI
#print axioms LibAccBkGate.EL
#print axioms LibAccBkGate.mem_head
#print axioms LibAccBkGate.mem_tail
#print axioms LibAccBkGate.ind_zero
#print axioms LibAccBkGate.mul_zero_cases
#print axioms LibAccBkGate.PI_wit
#print axioms LibAccBkGate.EL_wit
#print axioms LibAccBkGate.memL_sum
#print axioms LibAccBkGate.tup_pt
#print axioms LibAccBkGate.TB
#print axioms LibAccBkGate.Good
#print axioms LibAccBkGate.memL_false
#print axioms LibAccBkGate.TB_le
#print axioms LibAccBkGate.TB_add
#print axioms LibAccBkGate.TB_mulL
#print axioms LibAccBkGate.TB_const
#print axioms LibAccBkGate.TB_gsum
#print axioms LibAccBkGate.blk_i3
#print axioms LibAccBkGate.s3_le
#print axioms LibAccBkGate.i3_s3
#print axioms LibAccBkGate.blk_s
#print axioms LibAccBkGate.md_le
#print axioms LibAccBkGate.PI_bd
#print axioms LibAccBkGate.EL_bd
#print axioms LibAccBkGate.TB_mulR
#print axioms LibAccBkGate.Kc
#print axioms LibAccBkGate.gateB
#print axioms LibAccBkGate.gateB0
