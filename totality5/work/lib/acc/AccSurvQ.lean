/-
  lib/acc/AccSurvQ.lean — T46 shared library, P vs NP cell 5' (round 963, W66quad Q2 part 1). **Counting the J
  that keep a MOD_6 gate alive, for any set of zero positions.** AccSurvDP with the two zero positions x, y replaced
  by any predicate q: JQ q beta puts 0 on q and 1 or 2 elsewhere; surv_le, EE_bd, dead_even, dead_two, sv_zero carry
  over word for word. Used with the four zero positions of AccB3Nz. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Nz
import lib.acc.AccSurvDP
namespace LibAccSurvQ
set_option autoImplicit false
open LibAccF4
open LibAccM6Lf (St stp oddN)
open LibAccSubXor (upd bne)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccSurvDP (bsum bsum_congr bsum_le bsum_add bsum_c0 bsum_c1 St_congr St_le)

def JQ (q : Nat → Bool) (β : Nat → Bool) : Nat → Nat := fun i => cond (q i) 0 (cond (β i) 2 1)

def kap (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (i : Nat) (b : Bool) : Bool :=
  beqF (pw (cond (q i) 0 (cond b 2 1))) (pw (2 * j * a i))

theorem upd_same' (β : Nat → Bool) (m : Nat) (b : Bool) : upd β m b m = b := by
  show cond (Nat.beq m m) b (β m) = b
  rw [LibMod.beq_self]; rfl

theorem St_step (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) (β : Nat → Bool) (b : Bool) :
    St (JQ q (upd β m b)) a j (m + 1) = stp (St (JQ q β) a j m) (kap a j q m b) (oddN (a m)) := by
  show stp (St (JQ q (upd β m b)) a j m) (beqF (pw (JQ q (upd β m b) m)) (pw (2 * j * a m))) (oddN (a m)) = _
  rw [St_congr (JQ q (upd β m b)) (JQ q β) a j m (fun i hi => by
      show cond (q i) 0 (cond (upd β m b i) 2 1) = cond (q i) 0 (cond (β i) 2 1)
      have e : upd β m b i = β i := by
        show cond (Nat.beq i m) b (β i) = β i
        rw [bne i m (Nat.ne_of_lt hi)]; rfl
      rw [e])]
  show stp (St (JQ q β) a j m) (beqF (pw (cond (q m) 0 (cond (upd β m b m) 2 1))) (pw (2 * j * a m))) (oddN (a m)) = _
  rw [upd_same']; rfl

def U (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (s m : Nat) : Nat := bsum m (fun β => ind (Nat.beq (St (JQ q β) a j m) s))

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

theorem U_step0 (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) :
    U a j q 0 (m + 1) = cond (kap a j q m false) 0 (U a j q 0 m) + cond (kap a j q m true) 0 (U a j q 0 m) := by
  show bsum m (fun β => ind (Nat.beq (St (JQ q (upd β m false)) a j (m + 1)) 0))
    + bsum m (fun β => ind (Nat.beq (St (JQ q (upd β m true)) a j (m + 1)) 0)) = _
  have e1 := bsum_congr m (fun β => ind (Nat.beq (St (JQ q (upd β m false)) a j (m + 1)) 0))
    (fun β => cond (kap a j q m false) 0 (ind (Nat.beq (St (JQ q β) a j m) 0))) (fun β => by rw [St_step, i0])
  have e2 := bsum_congr m (fun β => ind (Nat.beq (St (JQ q (upd β m true)) a j (m + 1)) 0))
    (fun β => cond (kap a j q m true) 0 (ind (Nat.beq (St (JQ q β) a j m) 0))) (fun β => by rw [St_step, i0])
  rw [e1, e2, bsum_c0, bsum_c0]
  rfl

theorem U_step1 (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) :
    U a j q 1 (m + 1) = cond (kap a j q m false) (cond (oddN (a m)) (U a j q 0 m) 0) (U a j q 1 m)
      + cond (kap a j q m true) (cond (oddN (a m)) (U a j q 0 m) 0) (U a j q 1 m) := by
  show bsum m (fun β => ind (Nat.beq (St (JQ q (upd β m false)) a j (m + 1)) 1))
    + bsum m (fun β => ind (Nat.beq (St (JQ q (upd β m true)) a j (m + 1)) 1)) = _
  have e1 := bsum_congr m (fun β => ind (Nat.beq (St (JQ q (upd β m false)) a j (m + 1)) 1))
    (fun β => cond (kap a j q m false) (cond (oddN (a m)) (ind (Nat.beq (St (JQ q β) a j m) 0)) 0)
        (ind (Nat.beq (St (JQ q β) a j m) 1))) (fun β => by rw [St_step, i1])
  have e2 := bsum_congr m (fun β => ind (Nat.beq (St (JQ q (upd β m true)) a j (m + 1)) 1))
    (fun β => cond (kap a j q m true) (cond (oddN (a m)) (ind (Nat.beq (St (JQ q β) a j m) 0)) 0)
        (ind (Nat.beq (St (JQ q β) a j m) 1))) (fun β => by rw [St_step, i1])
  rw [e1, e2, bsum_c1, bsum_c1]
  rfl

def eS (k0 k1 od : Bool) (d e0 e1 : Nat) : Nat × Nat × Nat :=
  cond k0 (cond k1 (d + 1, 0, cond od e0 0) (d, e0, cond od (e1 + e0) e1))
    (cond k1 (d, e0, cond od (e1 + e0) e1) (d + 1, e0, e1))

def EE (a : Nat → Nat) (j : Nat) (q : Nat → Bool) : Nat → Nat × Nat × Nat
  | 0 => (0, 1, 0)
  | m + 1 => eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1 (EE a j q m).2.1 (EE a j q m).2.2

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

theorem dp (a : Nat → Nat) (j : Nat) (q : Nat → Bool) : ∀ m,
    U a j q 0 m ≤ 2 ^ (EE a j q m).1 * (EE a j q m).2.1 ∧ U a j q 1 m ≤ 2 ^ (EE a j q m).1 * (EE a j q m).2.2
  | 0 => ⟨Nat.le_refl 1, Nat.zero_le _⟩
  | m + 1 => by
    rw [U_step0, U_step1]
    exact stepB _ _ _ _ _ _ _ _ (dp a j q m).1 (dp a j q m).2

theorem sv_pt (s : Nat) (hs : s ≤ 2) : ind (!Nat.beq s 2) ≤ ind (Nat.beq s 0) + ind (Nat.beq s 1) :=
  match s, hs with
  | 0, _ => Nat.le_refl 1
  | 1, _ => Nat.le_refl 1
  | 2, _ => Nat.zero_le _
  | k + 3, h => absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 k)))

def sv (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (n : Nat) : Nat := bsum n (fun β => ind (!Nat.beq (St (JQ q β) a j n) 2))

theorem surv_le (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (n : Nat) :
    sv a j q n ≤ 2 ^ (EE a j q n).1 * ((EE a j q n).2.1 + (EE a j q n).2.2) := by
  have h1 : sv a j q n ≤ U a j q 0 n + U a j q 1 n := by
    unfold sv U
    rw [← bsum_add]
    exact bsum_le n _ _ (fun β => sv_pt _ (St_le _ a j n))
  have d := dp a j q n
  have eq : 2 ^ (EE a j q n).1 * (EE a j q n).2.1 + 2 ^ (EE a j q n).1 * (EE a j q n).2.2
      = 2 ^ (EE a j q n).1 * ((EE a j q n).2.1 + (EE a j q n).2.2) := by
    generalize 2 ^ (EE a j q n).1 = p
    generalize (EE a j q n).2.1 = e
    generalize (EE a j q n).2.2 = f
    lib_nat
  exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add d.1 d.2) (Nat.le_of_eq eq))

def half (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (i : Nat) : Bool := xor (kap a j q i false) (kap a j q i true)

def Hc (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) : Nat := gsum (fun i => ind (half a j q i)) m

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

theorem EE_bd (a : Nat → Nat) (j : Nat) (q : Nat → Bool) : ∀ m,
    (EE a j q m).2.1 ≤ 1 ∧ (EE a j q m).2.2 ≤ 1 + Hc a j q m ∧ (EE a j q m).1 + Hc a j q m = m
  | 0 => ⟨Nat.le_refl 1, Nat.zero_le _, rfl⟩
  | m + 1 => by
    have ih := EE_bd a j q m
    have s := eS_bd (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1 (EE a j q m).2.1
      (EE a j q m).2.2 (Hc a j q m) ih.1 ih.2.1
    refine ⟨s.1, s.2.1, ?_⟩
    show (EE a j q (m + 1)).1 + (Hc a j q m + ind (half a j q m)) = m + 1
    have e3 := s.2.2
    have eq : (EE a j q (m + 1)).1 + (Hc a j q m + ind (half a j q m))
        = ((EE a j q (m + 1)).1 + ind (half a j q m)) + Hc a j q m := by
      generalize (EE a j q (m + 1)).1 = p
      generalize Hc a j q m = r
      generalize ind (half a j q m) = r
      lib_nat
    rw [eq]
    show (eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1 (EE a j q m).2.1
      (EE a j q m).2.2).1 + ind (xor (kap a j q m false) (kap a j q m true)) + Hc a j q m = m + 1
    rw [e3, Nat.add_right_comm, ih.2.2]

theorem e0_step (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) (h : (EE a j q m).2.1 = 0) : (EE a j q (m + 1)).2.1 = 0 := by
  show (eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1 (EE a j q m).2.1
    (EE a j q m).2.2).2.1 = 0
  rw [h]
  cases kap a j q m false <;> cases kap a j q m true <;> cases oddN (a m) <;> rfl

theorem z_step (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) (h0 : (EE a j q m).2.1 = 0) (h1 : (EE a j q m).2.2 = 0) :
    (EE a j q (m + 1)).2.1 = 0 ∧ (EE a j q (m + 1)).2.2 = 0 := by
  show (eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1 (EE a j q m).2.1
    (EE a j q m).2.2).2.1 = 0 ∧ (eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1
    (EE a j q m).2.1 (EE a j q m).2.2).2.2 = 0
  rw [h0, h1]
  cases kap a j q m false <;> cases kap a j q m true <;> cases oddN (a m) <;> exact ⟨rfl, rfl⟩

theorem e0_stay (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) (h : (EE a j q m).2.1 = 0) : ∀ k, (EE a j q (m + k)).2.1 = 0
  | 0 => h
  | k + 1 => e0_step a j q (m + k) (e0_stay a j q m h k)

theorem z_stay (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) (h0 : (EE a j q m).2.1 = 0) (h1 : (EE a j q m).2.2 = 0) :
    ∀ k, (EE a j q (m + k)).2.1 = 0 ∧ (EE a j q (m + k)).2.2 = 0
  | 0 => ⟨h0, h1⟩
  | k + 1 => z_step a j q (m + k) (z_stay a j q m h0 h1 k).1 (z_stay a j q m h0 h1 k).2

theorem forced_step (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (m : Nat) (hk0 : kap a j q m false = true) (hk1 : kap a j q m true = true) :
    (EE a j q (m + 1)).2.1 = 0 ∧ (EE a j q (m + 1)).2.2 = cond (oddN (a m)) (EE a j q m).2.1 0 := by
  show (eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1 (EE a j q m).2.1
    (EE a j q m).2.2).2.1 = 0 ∧ (eS (kap a j q m false) (kap a j q m true) (oddN (a m)) (EE a j q m).1
    (EE a j q m).2.1 (EE a j q m).2.2).2.2 = _
  rw [hk0, hk1]; exact ⟨rfl, rfl⟩

theorem dead_even (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (p n : Nat) (hp : p < n) (hk0 : kap a j q p false = true)
    (hk1 : kap a j q p true = true) (he : oddN (a p) = false) : (EE a j q n).2.1 = 0 ∧ (EE a j q n).2.2 = 0 := by
  have f := forced_step a j q p hk0 hk1
  rw [he] at f
  obtain ⟨k, hk⟩ := Nat.le.dest hp
  rw [← hk]
  exact z_stay a j q (p + 1) f.1 f.2 k

theorem dead_two (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (p r n : Nat) (hpq : p < r) (hq : r < n)
    (hp0 : kap a j q p false = true) (hp1 : kap a j q p true = true)
    (hq0 : kap a j q r false = true) (hq1 : kap a j q r true = true) :
    (EE a j q n).2.1 = 0 ∧ (EE a j q n).2.2 = 0 := by
  have f := forced_step a j q p hp0 hp1
  obtain ⟨k, hk⟩ := Nat.le.dest hpq
  have e0q : (EE a j q r).2.1 = 0 := by rw [← hk]; exact e0_stay a j q (p + 1) f.1 k
  have g := forced_step a j q r hq0 hq1
  have g2 : (EE a j q (r + 1)).2.2 = 0 := by rw [g.2, e0q]; cases oddN (a r) <;> rfl
  obtain ⟨k2, hk2⟩ := Nat.le.dest hq
  rw [← hk2]
  exact z_stay a j q (r + 1) g.1 g2 k2

theorem sv_zero (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (n : Nat) (h : (EE a j q n).2.1 = 0 ∧ (EE a j q n).2.2 = 0) :
    sv a j q n = 0 := by
  have b := surv_le a j q n
  rw [h.1, h.2] at b
  exact Nat.eq_zero_of_le_zero b

end LibAccSurvQ

#print axioms LibAccSurvQ.JQ
#print axioms LibAccSurvQ.kap
#print axioms LibAccSurvQ.upd_same'
#print axioms LibAccSurvQ.St_step
#print axioms LibAccSurvQ.U
#print axioms LibAccSurvQ.i0
#print axioms LibAccSurvQ.i1
#print axioms LibAccSurvQ.U_step0
#print axioms LibAccSurvQ.U_step1
#print axioms LibAccSurvQ.eS
#print axioms LibAccSurvQ.EE
#print axioms LibAccSurvQ.dbl
#print axioms LibAccSurvQ.addb
#print axioms LibAccSurvQ.stepB
#print axioms LibAccSurvQ.dp
#print axioms LibAccSurvQ.sv_pt
#print axioms LibAccSurvQ.sv
#print axioms LibAccSurvQ.surv_le
#print axioms LibAccSurvQ.half
#print axioms LibAccSurvQ.Hc
#print axioms LibAccSurvQ.eS_bd
#print axioms LibAccSurvQ.EE_bd
#print axioms LibAccSurvQ.e0_step
#print axioms LibAccSurvQ.z_step
#print axioms LibAccSurvQ.e0_stay
#print axioms LibAccSurvQ.z_stay
#print axioms LibAccSurvQ.forced_step
#print axioms LibAccSurvQ.dead_even
#print axioms LibAccSurvQ.dead_two
#print axioms LibAccSurvQ.sv_zero
