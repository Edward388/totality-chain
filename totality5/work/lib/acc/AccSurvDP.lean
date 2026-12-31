/-
  lib/acc/AccSurvDP.lean — T46 shared library, P vs NP cell 5' (round 929d, W65 route (f), part 4). **Counting the J
  that keep a MOD_6 gate alive.** bsum n F sums F over the 2^n vectors beta on the first n inputs. Jb x y beta puts 0 at
  x and y and 1 or 2 elsewhere. The states of St (AccM6Lf) after m inputs are counted by U 0 m and U 1 m; one more
  input moves them by a 2 x 2 step that depends only on which of beta_m = 0, 1 kills (kap) and on the parity of the
  weight (U_step0, U_step1). Comparing with the integer recursion EE (stepB, dp) gives: the number of beta with
  St != 2 is at most 2^d (e0 + e1) (surv_le), with e0 <= 1, e1 <= 1 + H and d + H = m for H the number of inputs where
  exactly one beta value kills (EE_bd); e0 = e1 = 0 after a kill by both beta values at an even weight or after two
  such kills (EE_dead, EE_two). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairJ
namespace LibAccSurvDP
set_option autoImplicit false
open LibAccF4
open LibAccM6Lf (St stp oddN)
open LibAccSubXor (upd bne)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)

def bsum : Nat → ((Nat → Bool) → Nat) → Nat
  | 0, F => F (fun _ => false)
  | n + 1, F => bsum n (fun s => F (upd s n false)) + bsum n (fun s => F (upd s n true))

theorem bsum_congr : ∀ (n : Nat) (F G : (Nat → Bool) → Nat), (∀ s, F s = G s) → bsum n F = bsum n G
  | 0, _, _, h => h _
  | n + 1, F, G, h => by
    show bsum n (fun s => F (upd s n false)) + bsum n (fun s => F (upd s n true))
      = bsum n (fun s => G (upd s n false)) + bsum n (fun s => G (upd s n true))
    rw [bsum_congr n _ (fun s => G (upd s n false)) (fun s => h _),
      bsum_congr n _ (fun s => G (upd s n true)) (fun s => h _)]

theorem bsum_le : ∀ (n : Nat) (F G : (Nat → Bool) → Nat), (∀ s, F s ≤ G s) → bsum n F ≤ bsum n G
  | 0, _, _, h => h _
  | n + 1, _, _, h => Nat.add_le_add (bsum_le n _ _ (fun _ => h _)) (bsum_le n _ _ (fun _ => h _))

theorem bsum_add : ∀ (n : Nat) (F G : (Nat → Bool) → Nat), bsum n (fun s => F s + G s) = bsum n F + bsum n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    show bsum n (fun s => F (upd s n false) + G (upd s n false)) + bsum n (fun s => F (upd s n true) + G (upd s n true))
      = bsum n (fun s => F (upd s n false)) + bsum n (fun s => F (upd s n true))
        + (bsum n (fun s => G (upd s n false)) + bsum n (fun s => G (upd s n true)))
    rw [bsum_add n, bsum_add n]
    generalize bsum n (fun s => F (upd s n false)) = p
    generalize bsum n (fun s => F (upd s n true)) = q
    generalize bsum n (fun s => G (upd s n false)) = u
    generalize bsum n (fun s => G (upd s n true)) = v
    lib_nat

theorem bsum_one : ∀ n, bsum n (fun _ => 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show bsum n (fun _ => 1) + bsum n (fun _ => 1) = 2 ^ n * 2
    rw [bsum_one n]
    generalize 2 ^ n = p
    lib_nat

theorem bsum_zero : ∀ n, bsum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    show bsum n (fun _ => 0) + bsum n (fun _ => 0) = 0
    rw [bsum_zero n]

theorem bsum_c0 (n : Nat) (b : Bool) (F : (Nat → Bool) → Nat) :
    bsum n (fun s => cond b 0 (F s)) = cond b 0 (bsum n F) := by
  cases b
  · rfl
  · exact bsum_zero n

theorem bsum_c1 (n : Nat) (b od : Bool) (F G : (Nat → Bool) → Nat) :
    bsum n (fun s => cond b (cond od (F s) 0) (G s)) = cond b (cond od (bsum n F) 0) (bsum n G) := by
  cases b
  · rfl
  · cases od
    · exact bsum_zero n
    · rfl

theorem bsum_gsum (n : Nat) (P : Nat → (Nat → Bool) → Nat) : ∀ t,
    bsum n (fun s => gsum (fun g => P g s) t) = gsum (fun g => bsum n (P g)) t
  | 0 => bsum_zero n
  | t + 1 => by
    show bsum n (fun s => gsum (fun g => P g s) t + P t s) = gsum (fun g => bsum n (P g)) t + bsum n (P t)
    rw [bsum_add n, bsum_gsum n P t]

theorem St_congr (J J' : Nat → Nat) (a : Nat → Nat) (j : Nat) : ∀ m, (∀ i, i < m → J i = J' i) →
    St J a j m = St J' a j m
  | 0, _ => rfl
  | m + 1, h => by
    show stp (St J a j m) (beqF (pw (J m)) (pw (2 * j * a m))) (oddN (a m))
      = stp (St J' a j m) (beqF (pw (J' m)) (pw (2 * j * a m))) (oddN (a m))
    rw [St_congr J J' a j m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem stp_le (s : Nat) (hs : s ≤ 2) (k od : Bool) : stp s k od ≤ 2 := by
  unfold stp
  cases k
  · exact hs
  · cases od
    · exact Nat.le_refl 2
    · cases Nat.beq s 0
      · exact Nat.le_refl 2
      · exact Nat.le_succ 1

theorem St_le (J : Nat → Nat) (a : Nat → Nat) (j : Nat) : ∀ m, St J a j m ≤ 2
  | 0 => Nat.zero_le 2
  | m + 1 => stp_le _ (St_le J a j m) _ _

def Jb (x y : Nat) (β : Nat → Bool) : Nat → Nat := fun i => cond (Nat.beq i x || Nat.beq i y) 0 (cond (β i) 2 1)

def kap (a : Nat → Nat) (j x y i : Nat) (b : Bool) : Bool :=
  beqF (pw (cond (Nat.beq i x || Nat.beq i y) 0 (cond b 2 1))) (pw (2 * j * a i))

theorem upd_same' (β : Nat → Bool) (m : Nat) (b : Bool) : upd β m b m = b := by
  show cond (Nat.beq m m) b (β m) = b
  rw [LibMod.beq_self]; rfl

theorem St_step (a : Nat → Nat) (j x y m : Nat) (β : Nat → Bool) (b : Bool) :
    St (Jb x y (upd β m b)) a j (m + 1) = stp (St (Jb x y β) a j m) (kap a j x y m b) (oddN (a m)) := by
  show stp (St (Jb x y (upd β m b)) a j m) (beqF (pw (Jb x y (upd β m b) m)) (pw (2 * j * a m))) (oddN (a m)) = _
  rw [St_congr (Jb x y (upd β m b)) (Jb x y β) a j m (fun i hi => by
      show cond (Nat.beq i x || Nat.beq i y) 0 (cond (upd β m b i) 2 1) = cond (Nat.beq i x || Nat.beq i y) 0 (cond (β i) 2 1)
      have e : upd β m b i = β i := by
        show cond (Nat.beq i m) b (β i) = β i
        rw [bne i m (Nat.ne_of_lt hi)]; rfl
      rw [e])]
  show stp (St (Jb x y β) a j m) (beqF (pw (cond (Nat.beq m x || Nat.beq m y) 0 (cond (upd β m b m) 2 1))) (pw (2 * j * a m))) (oddN (a m)) = _
  rw [upd_same']; rfl

def U (a : Nat → Nat) (j x y s m : Nat) : Nat := bsum m (fun β => ind (Nat.beq (St (Jb x y β) a j m) s))

theorem i0 (s : Nat) (k od : Bool) : ind (Nat.beq (stp s k od) 0) = cond k 0 (ind (Nat.beq s 0)) := by
  unfold stp
  cases k
  · rfl
  · cases od
    · rfl
    · cases Nat.beq s 0 <;> rfl

theorem i1 (s : Nat) (k od : Bool) : ind (Nat.beq (stp s k od) 1) = cond k (cond od (ind (Nat.beq s 0)) 0) (ind (Nat.beq s 1)) := by
  unfold stp
  cases k
  · rfl
  · cases od
    · rfl
    · cases Nat.beq s 0 <;> rfl

theorem U_step0 (a : Nat → Nat) (j x y m : Nat) :
    U a j x y 0 (m + 1) = cond (kap a j x y m false) 0 (U a j x y 0 m) + cond (kap a j x y m true) 0 (U a j x y 0 m) := by
  show bsum m (fun β => ind (Nat.beq (St (Jb x y (upd β m false)) a j (m + 1)) 0))
    + bsum m (fun β => ind (Nat.beq (St (Jb x y (upd β m true)) a j (m + 1)) 0)) = _
  have e1 := bsum_congr m (fun β => ind (Nat.beq (St (Jb x y (upd β m false)) a j (m + 1)) 0))
    (fun β => cond (kap a j x y m false) 0 (ind (Nat.beq (St (Jb x y β) a j m) 0))) (fun β => by rw [St_step, i0])
  have e2 := bsum_congr m (fun β => ind (Nat.beq (St (Jb x y (upd β m true)) a j (m + 1)) 0))
    (fun β => cond (kap a j x y m true) 0 (ind (Nat.beq (St (Jb x y β) a j m) 0))) (fun β => by rw [St_step, i0])
  rw [e1, e2, bsum_c0, bsum_c0]
  rfl

theorem U_step1 (a : Nat → Nat) (j x y m : Nat) :
    U a j x y 1 (m + 1) = cond (kap a j x y m false) (cond (oddN (a m)) (U a j x y 0 m) 0) (U a j x y 1 m)
      + cond (kap a j x y m true) (cond (oddN (a m)) (U a j x y 0 m) 0) (U a j x y 1 m) := by
  show bsum m (fun β => ind (Nat.beq (St (Jb x y (upd β m false)) a j (m + 1)) 1))
    + bsum m (fun β => ind (Nat.beq (St (Jb x y (upd β m true)) a j (m + 1)) 1)) = _
  have e1 := bsum_congr m (fun β => ind (Nat.beq (St (Jb x y (upd β m false)) a j (m + 1)) 1))
    (fun β => cond (kap a j x y m false) (cond (oddN (a m)) (ind (Nat.beq (St (Jb x y β) a j m) 0)) 0)
        (ind (Nat.beq (St (Jb x y β) a j m) 1))) (fun β => by rw [St_step, i1])
  have e2 := bsum_congr m (fun β => ind (Nat.beq (St (Jb x y (upd β m true)) a j (m + 1)) 1))
    (fun β => cond (kap a j x y m true) (cond (oddN (a m)) (ind (Nat.beq (St (Jb x y β) a j m) 0)) 0)
        (ind (Nat.beq (St (Jb x y β) a j m) 1))) (fun β => by rw [St_step, i1])
  rw [e1, e2, bsum_c1, bsum_c1]
  rfl

def eS (k0 k1 od : Bool) (d e0 e1 : Nat) : Nat × Nat × Nat :=
  cond k0 (cond k1 (d + 1, 0, cond od e0 0) (d, e0, cond od (e1 + e0) e1))
    (cond k1 (d, e0, cond od (e1 + e0) e1) (d + 1, e0, e1))

def EE (a : Nat → Nat) (j x y : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 1, 0)
  | m + 1 => eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1 (EE a j x y m).2.1 (EE a j x y m).2.2

theorem dbl (p u e : Nat) (h : u ≤ p * e) : u + u ≤ p * 2 * e := by
  have h2 := Nat.add_le_add h h
  have eq : p * e + p * e = p * 2 * e := by lib_nat
  rw [eq] at h2; exact h2

theorem addb (p u v e f : Nat) (hu : u ≤ p * e) (hv : v ≤ p * f) : v + u ≤ p * (f + e) := by
  have h2 := Nat.add_le_add hv hu
  have eq : p * f + p * e = p * (f + e) := by lib_nat
  rw [eq] at h2; exact h2

theorem stepB (k0 k1 od : Bool) (d e0 e1 u0 u1 : Nat) (h0 : u0 ≤ 2 ^ d * e0) (h1 : u1 ≤ 2 ^ d * e1) :
    cond k0 0 u0 + cond k1 0 u0 ≤ 2 ^ (eS k0 k1 od d e0 e1).1 * (eS k0 k1 od d e0 e1).2.1 ∧
    cond k0 (cond od u0 0) u1 + cond k1 (cond od u0 0) u1 ≤ 2 ^ (eS k0 k1 od d e0 e1).1 * (eS k0 k1 od d e0 e1).2.2 := by
  cases k0 <;> cases k1 <;> cases od
  · exact ⟨dbl _ _ _ h0, dbl _ _ _ h1⟩
  · exact ⟨dbl _ _ _ h0, dbl _ _ _ h1⟩
  · exact ⟨h0, h1⟩
  · exact ⟨h0, addb _ _ _ _ _ h0 h1⟩
  · exact ⟨by show 0 + u0 ≤ 2 ^ d * e0; rw [Nat.zero_add]; exact h0,
      by show 0 + u1 ≤ 2 ^ d * e1; rw [Nat.zero_add]; exact h1⟩
  · exact ⟨by show 0 + u0 ≤ 2 ^ d * e0; rw [Nat.zero_add]; exact h0,
      by show u0 + u1 ≤ 2 ^ d * (e1 + e0); exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (addb _ _ _ _ _ h0 h1)⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, dbl _ _ _ h0⟩

theorem dp (a : Nat → Nat) (j x y : Nat) : ∀ m,
    U a j x y 0 m ≤ 2 ^ (EE a j x y m).1 * (EE a j x y m).2.1 ∧ U a j x y 1 m ≤ 2 ^ (EE a j x y m).1 * (EE a j x y m).2.2
  | 0 => ⟨Nat.le_refl 1, Nat.zero_le _⟩
  | m + 1 => by
    rw [U_step0, U_step1]
    exact stepB _ _ _ _ _ _ _ _ (dp a j x y m).1 (dp a j x y m).2

theorem sv_pt (s : Nat) (hs : s ≤ 2) : ind (!Nat.beq s 2) ≤ ind (Nat.beq s 0) + ind (Nat.beq s 1) :=
  match s, hs with
  | 0, _ => Nat.le_refl 1
  | 1, _ => Nat.le_refl 1
  | 2, _ => Nat.zero_le _
  | k + 3, h => absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 k)))

def sv (a : Nat → Nat) (j x y n : Nat) : Nat := bsum n (fun β => ind (!Nat.beq (St (Jb x y β) a j n) 2))

theorem surv_le (a : Nat → Nat) (j x y n : Nat) :
    sv a j x y n ≤ 2 ^ (EE a j x y n).1 * ((EE a j x y n).2.1 + (EE a j x y n).2.2) := by
  have h1 : sv a j x y n ≤ U a j x y 0 n + U a j x y 1 n := by
    unfold sv U
    rw [← bsum_add]
    exact bsum_le n _ _ (fun β => sv_pt _ (St_le _ a j n))
  have d := dp a j x y n
  have eq : 2 ^ (EE a j x y n).1 * (EE a j x y n).2.1 + 2 ^ (EE a j x y n).1 * (EE a j x y n).2.2
      = 2 ^ (EE a j x y n).1 * ((EE a j x y n).2.1 + (EE a j x y n).2.2) := by
    generalize 2 ^ (EE a j x y n).1 = p
    generalize (EE a j x y n).2.1 = e
    generalize (EE a j x y n).2.2 = f
    lib_nat
  exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add d.1 d.2) (Nat.le_of_eq eq))

def half (a : Nat → Nat) (j x y i : Nat) : Bool := xor (kap a j x y i false) (kap a j x y i true)

def Hc (a : Nat → Nat) (j x y : Nat) (m : Nat) : Nat := gsum (fun i => ind (half a j x y i)) m

theorem eS_bd (k0 k1 od : Bool) (d e0 e1 H : Nat) (h0 : e0 ≤ 1) (h1 : e1 ≤ 1 + H) :
    (eS k0 k1 od d e0 e1).2.1 ≤ 1 ∧ (eS k0 k1 od d e0 e1).2.2 ≤ 1 + (H + ind (xor k0 k1)) ∧
    (eS k0 k1 od d e0 e1).1 + ind (xor k0 k1) = d + 1 := by
  cases k0 <;> cases k1 <;> cases od
  · exact ⟨h0, h1, rfl⟩
  · exact ⟨h0, h1, rfl⟩
  · exact ⟨h0, Nat.le_trans h1 (Nat.le_succ _), rfl⟩
  · exact ⟨h0, Nat.le_trans (Nat.add_le_add h1 h0) (Nat.le_of_eq rfl), rfl⟩
  · exact ⟨h0, Nat.le_trans h1 (Nat.le_succ _), rfl⟩
  · exact ⟨h0, Nat.le_trans (Nat.add_le_add h1 h0) (Nat.le_of_eq rfl), rfl⟩
  · exact ⟨Nat.zero_le 1, Nat.zero_le _, rfl⟩
  · exact ⟨Nat.zero_le 1, Nat.le_trans h0 (Nat.le_add_right 1 _), rfl⟩

theorem EE_bd (a : Nat → Nat) (j x y : Nat) : ∀ m,
    (EE a j x y m).2.1 ≤ 1 ∧ (EE a j x y m).2.2 ≤ 1 + Hc a j x y m ∧ (EE a j x y m).1 + Hc a j x y m = m
  | 0 => ⟨Nat.le_refl 1, Nat.zero_le _, rfl⟩
  | m + 1 => by
    have ih := EE_bd a j x y m
    have s := eS_bd (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1 (EE a j x y m).2.1
      (EE a j x y m).2.2 (Hc a j x y m) ih.1 ih.2.1
    refine ⟨s.1, s.2.1, ?_⟩
    show (EE a j x y (m + 1)).1 + (Hc a j x y m + ind (half a j x y m)) = m + 1
    have e3 := s.2.2
    have eq : (EE a j x y (m + 1)).1 + (Hc a j x y m + ind (half a j x y m))
        = ((EE a j x y (m + 1)).1 + ind (half a j x y m)) + Hc a j x y m := by
      generalize (EE a j x y (m + 1)).1 = p
      generalize Hc a j x y m = q
      generalize ind (half a j x y m) = r
      lib_nat
    rw [eq]
    show (eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1 (EE a j x y m).2.1
      (EE a j x y m).2.2).1 + ind (xor (kap a j x y m false) (kap a j x y m true)) + Hc a j x y m = m + 1
    rw [e3, Nat.add_right_comm, ih.2.2]

theorem e0_step (a : Nat → Nat) (j x y m : Nat) (h : (EE a j x y m).2.1 = 0) : (EE a j x y (m + 1)).2.1 = 0 := by
  show (eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1 (EE a j x y m).2.1
    (EE a j x y m).2.2).2.1 = 0
  rw [h]
  cases kap a j x y m false <;> cases kap a j x y m true <;> cases oddN (a m) <;> rfl

theorem z_step (a : Nat → Nat) (j x y m : Nat) (h0 : (EE a j x y m).2.1 = 0) (h1 : (EE a j x y m).2.2 = 0) :
    (EE a j x y (m + 1)).2.1 = 0 ∧ (EE a j x y (m + 1)).2.2 = 0 := by
  show (eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1 (EE a j x y m).2.1
    (EE a j x y m).2.2).2.1 = 0 ∧ (eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1
    (EE a j x y m).2.1 (EE a j x y m).2.2).2.2 = 0
  rw [h0, h1]
  cases kap a j x y m false <;> cases kap a j x y m true <;> cases oddN (a m) <;> exact ⟨rfl, rfl⟩

theorem e0_stay (a : Nat → Nat) (j x y m : Nat) (h : (EE a j x y m).2.1 = 0) : ∀ k, (EE a j x y (m + k)).2.1 = 0
  | 0 => h
  | k + 1 => e0_step a j x y (m + k) (e0_stay a j x y m h k)

theorem z_stay (a : Nat → Nat) (j x y m : Nat) (h0 : (EE a j x y m).2.1 = 0) (h1 : (EE a j x y m).2.2 = 0) :
    ∀ k, (EE a j x y (m + k)).2.1 = 0 ∧ (EE a j x y (m + k)).2.2 = 0
  | 0 => ⟨h0, h1⟩
  | k + 1 => z_step a j x y (m + k) (z_stay a j x y m h0 h1 k).1 (z_stay a j x y m h0 h1 k).2

theorem forced_step (a : Nat → Nat) (j x y m : Nat) (hk0 : kap a j x y m false = true) (hk1 : kap a j x y m true = true) :
    (EE a j x y (m + 1)).2.1 = 0 ∧ (EE a j x y (m + 1)).2.2 = cond (oddN (a m)) (EE a j x y m).2.1 0 := by
  show (eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1 (EE a j x y m).2.1
    (EE a j x y m).2.2).2.1 = 0 ∧ (eS (kap a j x y m false) (kap a j x y m true) (oddN (a m)) (EE a j x y m).1
    (EE a j x y m).2.1 (EE a j x y m).2.2).2.2 = _
  rw [hk0, hk1]; exact ⟨rfl, rfl⟩

theorem dead_even (a : Nat → Nat) (j x y p n : Nat) (hp : p < n) (hk0 : kap a j x y p false = true)
    (hk1 : kap a j x y p true = true) (he : oddN (a p) = false) : (EE a j x y n).2.1 = 0 ∧ (EE a j x y n).2.2 = 0 := by
  have f := forced_step a j x y p hk0 hk1
  rw [he] at f
  obtain ⟨k, hk⟩ := Nat.le.dest hp
  rw [← hk]
  exact z_stay a j x y (p + 1) f.1 f.2 k

theorem dead_two (a : Nat → Nat) (j x y p q n : Nat) (hpq : p < q) (hq : q < n)
    (hp0 : kap a j x y p false = true) (hp1 : kap a j x y p true = true)
    (hq0 : kap a j x y q false = true) (hq1 : kap a j x y q true = true) :
    (EE a j x y n).2.1 = 0 ∧ (EE a j x y n).2.2 = 0 := by
  have f := forced_step a j x y p hp0 hp1
  obtain ⟨k, hk⟩ := Nat.le.dest hpq
  have e0q : (EE a j x y q).2.1 = 0 := by rw [← hk]; exact e0_stay a j x y (p + 1) f.1 k
  have g := forced_step a j x y q hq0 hq1
  have g2 : (EE a j x y (q + 1)).2.2 = 0 := by rw [g.2, e0q]; cases oddN (a q) <;> rfl
  obtain ⟨k2, hk2⟩ := Nat.le.dest hq
  rw [← hk2]
  exact z_stay a j x y (q + 1) g.1 g2 k2

theorem sv_zero (a : Nat → Nat) (j x y n : Nat) (h : (EE a j x y n).2.1 = 0 ∧ (EE a j x y n).2.2 = 0) :
    sv a j x y n = 0 := by
  have b := surv_le a j x y n
  rw [h.1, h.2] at b
  exact Nat.eq_zero_of_le_zero b

end LibAccSurvDP

#print axioms LibAccSurvDP.bsum
#print axioms LibAccSurvDP.bsum_congr
#print axioms LibAccSurvDP.bsum_le
#print axioms LibAccSurvDP.bsum_add
#print axioms LibAccSurvDP.bsum_one
#print axioms LibAccSurvDP.bsum_zero
#print axioms LibAccSurvDP.bsum_c0
#print axioms LibAccSurvDP.bsum_c1
#print axioms LibAccSurvDP.bsum_gsum
#print axioms LibAccSurvDP.St_congr
#print axioms LibAccSurvDP.stp_le
#print axioms LibAccSurvDP.St_le
#print axioms LibAccSurvDP.Jb
#print axioms LibAccSurvDP.kap
#print axioms LibAccSurvDP.upd_same'
#print axioms LibAccSurvDP.St_step
#print axioms LibAccSurvDP.U
#print axioms LibAccSurvDP.i0
#print axioms LibAccSurvDP.i1
#print axioms LibAccSurvDP.U_step0
#print axioms LibAccSurvDP.U_step1
#print axioms LibAccSurvDP.eS
#print axioms LibAccSurvDP.EE
#print axioms LibAccSurvDP.dbl
#print axioms LibAccSurvDP.addb
#print axioms LibAccSurvDP.stepB
#print axioms LibAccSurvDP.dp
#print axioms LibAccSurvDP.sv_pt
#print axioms LibAccSurvDP.sv
#print axioms LibAccSurvDP.surv_le
#print axioms LibAccSurvDP.half
#print axioms LibAccSurvDP.Hc
#print axioms LibAccSurvDP.eS_bd
#print axioms LibAccSurvDP.EE_bd
#print axioms LibAccSurvDP.e0_step
#print axioms LibAccSurvDP.z_step
#print axioms LibAccSurvDP.e0_stay
#print axioms LibAccSurvDP.z_stay
#print axioms LibAccSurvDP.forced_step
#print axioms LibAccSurvDP.dead_even
#print axioms LibAccSurvDP.dead_two
#print axioms LibAccSurvDP.sv_zero
