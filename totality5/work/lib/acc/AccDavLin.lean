/-
  lib/acc/AccDavLin.lean — T46 shared library, P vs NP cell 5' (round 1025, Davenport ladder step 3).
  **Linear Davenport bound for Z_6^B in vector form** (dav_lin): any n >= 10B + 1 vectors of Z_6^B have a nonempty
  subset summing to 0 mod 6 in every coordinate. Window 5 proved the same bound first in its gate-list form
  (totality5 found/Pnp2557-Pnp2560, W59); this module is the library form for general vectors. Greedy character
  covering (greedy) as in Alford-Granville-Pomerance, Annals 139 (1994), proof of Thm 1.1 (original checked):
  each step covers at least 1/6 of the remaining characters (pig6, cntG_part), so 6^n |S_n| <= 5^n 6^B, and
  5^10 * 6 < 6^10 empties S at n = 10B + 1 (pw_step); then AccDavCover.dav_cover. Lean 4 core only, no axioms.
-/
import lib.acc.AccDavCover
namespace LibAccDavLin
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)

open LibAccChar6 (F7 K7 zp zp_add zp_md chi setN allZ6)
open LibAccDavCover (anyT sumG dav_cover)

/-- Powers by recursion (avoids core pow lemmas). -/
def p (q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => p q n * q

theorem p_add (q m : Nat) : ∀ k, p q (m + k) = p q m * p q k
  | 0 => by show p q m = p q m * 1; rw [Nat.mul_one]
  | k + 1 => by
    show p q (m + k) * q = p q m * (p q k * q)
    rw [p_add q m k]; generalize p q m = x; generalize p q k = y; lib_nat

def sum6N (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem sum6N_congr (f g : Nat → Nat) (h : ∀ t, f t = g t) : sum6N f = sum6N g := by
  unfold sum6N; rw [h 0, h 1, h 2, h 3, h 4, h 5]

/-- Number of grid points c in {0..5}^B with P c. -/
def cntG (P : (Nat → Nat) → Bool) : Nat → Nat
  | 0 => cond (P (fun _ => 0)) 1 0
  | B + 1 => sum6N (fun t => cntG (fun c => P (setN c B t)) B)

theorem cntG_congr : ∀ B (P Q : (Nat → Nat) → Bool), (∀ c, P c = Q c) → cntG P B = cntG Q B
  | 0, _, _, h => by show cond _ 1 0 = cond _ 1 0; rw [h]
  | B + 1, P, Q, h => sum6N_congr _ _ (fun t => cntG_congr B _ _ (fun c => h _))

theorem sum6N_le (f : Nat → Nat) (k : Nat) (h : ∀ t, f t ≤ k) : sum6N f ≤ k * 6 := by
  have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)
  have e : k + k + k + k + k + k = k * 6 := by lib_nat
  rw [e] at this; exact this

theorem cntG_le : ∀ B (P : (Nat → Nat) → Bool), cntG P B ≤ p 6 B
  | 0, P => by show cond (P (fun _ => 0)) 1 0 ≤ 1; cases P (fun _ => 0) <;> decide
  | B + 1, P => sum6N_le _ _ (fun t => cntG_le B _)

theorem sum6N_swap (X : Nat → Nat → Nat) :
    sum6N (fun s => sum6N (fun t => X s t)) = sum6N (fun t => sum6N (fun s => X s t)) := by
  show X 0 0 + X 0 1 + X 0 2 + X 0 3 + X 0 4 + X 0 5 + (X 1 0 + X 1 1 + X 1 2 + X 1 3 + X 1 4 + X 1 5)
    + (X 2 0 + X 2 1 + X 2 2 + X 2 3 + X 2 4 + X 2 5) + (X 3 0 + X 3 1 + X 3 2 + X 3 3 + X 3 4 + X 3 5)
    + (X 4 0 + X 4 1 + X 4 2 + X 4 3 + X 4 4 + X 4 5) + (X 5 0 + X 5 1 + X 5 2 + X 5 3 + X 5 4 + X 5 5)
    = X 0 0 + X 1 0 + X 2 0 + X 3 0 + X 4 0 + X 5 0 + (X 0 1 + X 1 1 + X 2 1 + X 3 1 + X 4 1 + X 5 1)
    + (X 0 2 + X 1 2 + X 2 2 + X 3 2 + X 4 2 + X 5 2) + (X 0 3 + X 1 3 + X 2 3 + X 3 3 + X 4 3 + X 5 3)
    + (X 0 4 + X 1 4 + X 2 4 + X 3 4 + X 4 4 + X 5 4) + (X 0 5 + X 1 5 + X 2 5 + X 3 5 + X 4 5 + X 5 5)
  lib_nat

theorem sum6N_add (f g : Nat → Nat) : sum6N (fun t => f t + g t) = sum6N f + sum6N g := by
  show f 0 + g 0 + (f 1 + g 1) + (f 2 + g 2) + (f 3 + g 3) + (f 4 + g 4) + (f 5 + g 5)
    = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + (g 0 + g 1 + g 2 + g 3 + g 4 + g 5)
  lib_nat

/-- Splitting a count by a second predicate. -/
theorem cntG_split : ∀ B (P Q : (Nat → Nat) → Bool), cntG P B = cntG (fun c => P c && Q c) B + cntG (fun c => P c && !Q c) B
  | 0, P, Q => by
    show cond (P (fun _ => 0)) 1 0 = cond (P (fun _ => 0) && Q (fun _ => 0)) 1 0 + cond (P (fun _ => 0) && !Q (fun _ => 0)) 1 0
    cases P (fun _ => 0) <;> cases Q (fun _ => 0) <;> rfl
  | B + 1, P, Q => by
    show sum6N (fun t => cntG (fun c => P (setN c B t)) B)
      = sum6N (fun t => cntG (fun c => P (setN c B t) && Q (setN c B t)) B) + sum6N (fun t => cntG (fun c => P (setN c B t) && !Q (setN c B t)) B)
    rw [← sum6N_add]; exact sum6N_congr _ _ (fun t => cntG_split B _ _)

/-- Partition of a count by a residue e c < 6. -/
theorem cntG_part : ∀ B (S : (Nat → Nat) → Bool) (e : (Nat → Nat) → Nat), (∀ c, e c < 6) →
    cntG S B = sum6N (fun t => cntG (fun c => S c && Nat.beq (e c) t) B)
  | 0, S, e, he => by
    show cond (S (fun _ => 0)) 1 0 = sum6N (fun t => cond (S (fun _ => 0) && Nat.beq (e (fun _ => 0)) t) 1 0)
    have h := he (fun _ => 0)
    generalize e (fun _ => 0) = v at h
    cases S (fun _ => 0)
    · rfl
    · match v, h with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | B + 1, S, e, he => by
    show sum6N (fun s => cntG (fun c => S (setN c B s)) B)
      = sum6N (fun t => sum6N (fun s => cntG (fun c => S (setN c B s) && Nat.beq (e (setN c B s)) t) B))
    rw [sum6N_congr _ _ (fun s => cntG_part B (fun c => S (setN c B s)) (fun c => e (setN c B s)) (fun c => he _))]
    exact sum6N_swap (fun s t => cntG (fun c => S (setN c B s) && Nat.beq (e (setN c B s)) t) B)

theorem blt_false_le {k j : Nat} (h : Nat.blt k j = false) : j ≤ k :=
  match Nat.lt_or_ge k j with
  | .inl hl => absurd ((LibAccFanin1.blt_t hl).symm.trans h) (fun q => Bool.noConfusion q)
  | .inr hg => hg

theorem blt_true_lt {k j : Nat} (h : Nat.blt k j = true) : k < j := Nat.le_of_ble_eq_true h

/-- Pigeonhole for six numbers. -/
theorem pig6 (f : Nat → Nat) : ∃ t, t < 6 ∧ sum6N f ≤ f t * 6 := by
  cases e0 : Nat.blt (f 0 * 6) (sum6N f)
  · exact ⟨0, by decide, blt_false_le e0⟩
  cases e1 : Nat.blt (f 1 * 6) (sum6N f)
  · exact ⟨1, by decide, blt_false_le e1⟩
  cases e2 : Nat.blt (f 2 * 6) (sum6N f)
  · exact ⟨2, by decide, blt_false_le e2⟩
  cases e3 : Nat.blt (f 3 * 6) (sum6N f)
  · exact ⟨3, by decide, blt_false_le e3⟩
  cases e4 : Nat.blt (f 4 * 6) (sum6N f)
  · exact ⟨4, by decide, blt_false_le e4⟩
  cases e5 : Nat.blt (f 5 * 6) (sum6N f)
  · exact ⟨5, by decide, blt_false_le e5⟩
  have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (blt_true_lt e0) (blt_true_lt e1)) (blt_true_lt e2)) (blt_true_lt e3)) (blt_true_lt e4)) (blt_true_lt e5)
  have l : f 0 * 6 + 1 + (f 1 * 6 + 1) + (f 2 * 6 + 1) + (f 3 * 6 + 1) + (f 4 * 6 + 1) + (f 5 * 6 + 1) = sum6N f * 6 + 6 := by
    unfold sum6N; lib_nat
  have r : sum6N f + sum6N f + sum6N f + sum6N f + sum6N f + sum6N f = sum6N f * 6 := by lib_nat
  rw [l, r] at this
  exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right (sum6N f * 6) 5)) this) (Nat.lt_irrefl _)

theorem add_rc (x y : Nat) : ∀ a, x + a = y + a → x = y
  | 0, h => h
  | a + 1, h => add_rc x y a (Nat.succ.inj h)

/-- Exponent of a character: sum_b c_b v_b. -/
def exS (c v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | B + 1 => exS c v B + c B * v B

theorem chi_ex (c v : Nat → Nat) : ∀ B, chi c v B = zp (exS c v B)
  | 0 => rfl
  | B + 1 => by
    show K7.mul (chi c v B) (zp (c B * v B)) = zp (exS c v B + c B * v B)
    rw [chi_ex c v B, zp_add]

theorem exS_congr (c c' v : Nat → Nat) : ∀ B, (∀ b, b < B → c b = c' b) → exS c v B = exS c' v B
  | 0, _ => rfl
  | B + 1, h => by
    show exS c v B + c B * v B = exS c' v B + c' B * v B
    rw [exS_congr c c' v B (fun b hb => h b (Nat.lt_succ_of_lt hb)), h B (Nat.lt_succ_self B)]

/-- Characters not yet covered by a_0..a_{n-1}. -/
def nc (g : Nat → Nat → Nat) (B : Nat) (a : Nat → Nat) (c : Nat → Nat) : Nat → Bool
  | 0 => true
  | n + 1 => nc g B a c n && !Nat.beq (md 6 (exS c (g n) B)) (a n)

theorem nc_congrA (g : Nat → Nat → Nat) (B : Nat) (a a' : Nat → Nat) (c : Nat → Nat) :
    ∀ n, (∀ i, i < n → a i = a' i) → nc g B a c n = nc g B a' c n
  | 0, _ => rfl
  | n + 1, h => by
    show (nc g B a c n && !Nat.beq (md 6 (exS c (g n) B)) (a n)) = (nc g B a' c n && !Nat.beq (md 6 (exS c (g n) B)) (a' n))
    rw [nc_congrA g B a a' c n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem nc_congrC (g : Nat → Nat → Nat) (B : Nat) (a : Nat → Nat) (c c' : Nat → Nat) (hc : ∀ b, b < B → c b = c' b) :
    ∀ n, nc g B a c n = nc g B a c' n
  | 0 => rfl
  | n + 1 => by
    show (nc g B a c n && !Nat.beq (md 6 (exS c (g n) B)) (a n)) = (nc g B a c' n && !Nat.beq (md 6 (exS c' (g n) B)) (a n))
    rw [nc_congrC g B a c c' hc n, exS_congr c c' (g n) B hc]

theorem nc_false (g : Nat → Nat → Nat) (B : Nat) (a : Nat → Nat) (c : Nat → Nat) :
    ∀ n, nc g B a c n = false → ∃ i, i < n ∧ md 6 (exS c (g i) B) = a i
  | 0, h => absurd h (fun q => Bool.noConfusion q)
  | n + 1, h => by
    have h' : (nc g B a c n && !Nat.beq (md 6 (exS c (g n) B)) (a n)) = false := h
    cases e1 : nc g B a c n
    · obtain ⟨i, hi, he⟩ := nc_false g B a c n e1
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
    · cases e2 : Nat.beq (md 6 (exS c (g n) B)) (a n)
      · rw [e1, e2] at h'; exact absurd h' (fun q => Bool.noConfusion q)
      · exact ⟨n, Nat.lt_succ_self n, Nat.eq_of_beq_eq_true e2⟩

/-- **Greedy covering** (AGP, proof of Thm 1.1): exponents a_0..a_{n-1} leaving at most a (5/6)^n fraction of the
    characters in S uncovered. -/
theorem greedy (g : Nat → Nat → Nat) (B : Nat) : ∀ n (S : (Nat → Nat) → Bool),
    ∃ a : Nat → Nat, p 6 n * cntG (fun c => S c && nc g B a c n) B ≤ p 5 n * cntG S B
  | 0, S => ⟨fun _ => 0, by
      show 1 * cntG (fun c => S c && true) B ≤ 1 * cntG S B
      rw [cntG_congr B (fun c => S c && true) S (fun c => by cases S c <;> rfl)]; exact Nat.le_refl _⟩
  | n + 1, S => by
    let e : (Nat → Nat) → Nat := fun c => md 6 (exS c (g n) B)
    have he : ∀ c, e c < 6 := fun c => LibMod.md_lt (by decide) _
    obtain ⟨t, _, ht⟩ := pig6 (fun t => cntG (fun c => S c && Nat.beq (e c) t) B)
    rw [← cntG_part B S e he] at ht
    have hs := cntG_split B S (fun c => Nat.beq (e c) t)
    obtain ⟨a', ha'⟩ := greedy g B n (fun c => S c && !Nat.beq (e c) t)
    refine ⟨fun i => cond (Nat.beq i n) t (a' i), ?_⟩
    have hc : cntG (fun c => S c && nc g B (fun i => cond (Nat.beq i n) t (a' i)) c (n + 1)) B
        = cntG (fun c => (S c && !Nat.beq (e c) t) && nc g B a' c n) B := cntG_congr B _ _ (fun c => by
      show (S c && (nc g B (fun i => cond (Nat.beq i n) t (a' i)) c n
          && !Nat.beq (md 6 (exS c (g n) B)) (cond (Nat.beq n n) t (a' n)))) = _
      rw [nc_congrA g B _ a' c n (fun i hi => by show cond (Nat.beq i n) t (a' i) = a' i; rw [LibAccCube1.beq_lt i n hi]; rfl),
        LibMod.beq_self]
      show (S c && (nc g B a' c n && !Nat.beq (e c) t)) = ((S c && !Nat.beq (e c) t) && nc g B a' c n)
      cases S c <;> cases nc g B a' c n <;> cases Nat.beq (e c) t <;> rfl)
    rw [hc]
    generalize cntG (fun c => (S c && !Nat.beq (e c) t) && nc g B a' c n) B = Z at ha'
    generalize cntG (fun c => S c && Nat.beq (e c) t) B = ct at hs ht
    generalize cntG (fun c => S c && !Nat.beq (e c) t) B = cs at hs ha'
    generalize cntG S B = cS at hs ht
    -- 6 cs <= 5 cS from cS = ct + cs, cS <= 6 ct
    rw [hs] at ht
    rw [hs]
    obtain ⟨k, hk⟩ := Nat.le.dest ht
    have h5 : cs + k = ct * 5 := add_rc _ _ ct (by
      have : ct + cs + k = ct * 5 + ct := by rw [hk]; generalize ct = u; lib_nat
      rw [← this]; generalize ct = u; generalize cs = v; lib_nat)
    have h6 : cs * 6 ≤ (ct + cs) * 5 := Nat.le.intro (k := k) (by
      have : (ct + cs) * 5 = cs * 5 + ct * 5 := by generalize ct = u; generalize cs = v; lib_nat
      rw [this, ← h5]; generalize cs = v; generalize k = w; lib_nat)
    show p 6 n * 6 * Z ≤ p 5 n * 5 * (ct + cs)
    have s1 : p 6 n * 6 * Z = p 6 n * Z * 6 := by generalize p 6 n = x; lib_nat
    have s2 : p 5 n * 5 * (ct + cs) = p 5 n * ((ct + cs) * 5) := by generalize p 5 n = x; lib_nat
    rw [s1, s2]
    have m1 := Nat.mul_le_mul_right 6 ha'
    have m2 := Nat.mul_le_mul_left (p 5 n) h6
    have s3 : p 5 n * cs * 6 = p 5 n * (cs * 6) := by generalize p 5 n = x; lib_nat
    rw [s3] at m1
    exact Nat.le_trans m1 m2

theorem sum6N_zero (f : Nat → Nat) (h : sum6N f = 0) : ∀ t, t < 6 → f t = 0 := by
  have z : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    cases b
    · exact ⟨hab, rfl⟩
    · exact absurd hab (fun q => Nat.noConfusion q)
  unfold sum6N at h
  obtain ⟨h1, h5⟩ := z _ _ h
  obtain ⟨h2, h4⟩ := z _ _ h1
  obtain ⟨h3, h3'⟩ := z _ _ h2
  obtain ⟨h4', h2'⟩ := z _ _ h3
  obtain ⟨h0, h1'⟩ := z _ _ h4'
  intro t ht
  match t, ht with
  | 0, _ => exact h0
  | 1, _ => exact h1'
  | 2, _ => exact h2'
  | 3, _ => exact h3'
  | 4, _ => exact h4
  | 5, _ => exact h5
  | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

theorem cntG_zero_inv : ∀ B (P : (Nat → Nat) → Bool), (∀ c c', (∀ b, b < B → c b = c' b) → P c = P c') →
    cntG P B = 0 → ∀ c, (∀ b, b < B → c b < 6) → P c = false
  | 0, P, hP, h0, c, _ => by
    rw [hP c (fun _ => 0) (fun b hb => absurd hb (Nat.not_lt_zero b))]
    have h0' : cond (P (fun _ => 0)) 1 0 = 0 := h0
    cases e : P (fun _ => 0)
    · rfl
    · rw [e] at h0'; exact absurd h0' (fun q => Nat.noConfusion q)
  | B + 1, P, hP, h0, c, hc => by
    have hs : ∀ (c c' : Nat → Nat) (t : Nat), (∀ b, b < B → c b = c' b) → ∀ b, b < B + 1 → setN c B t b = setN c' B t b :=
      fun c c' t h b hb => by
        show cond (Nat.beq b B) t (c b) = cond (Nat.beq b B) t (c' b)
        cases e : Nat.beq b B
        · match Nat.lt_or_ge b B with
          | .inl hl => exact h b hl
          | .inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hb) hg, LibMod.beq_self] at e; exact absurd e (fun q => Bool.noConfusion q)
        · rfl
    have hself : ∀ b, b < B + 1 → c b = setN c B (c B) b := fun b _ => by
      show c b = cond (Nat.beq b B) (c B) (c b)
      cases e : Nat.beq b B
      · rfl
      · rw [Nat.eq_of_beq_eq_true e]; rfl
    rw [hP c (setN c B (c B)) hself]
    exact cntG_zero_inv B (fun c' => P (setN c' B (c B))) (fun c1 c2 h => hP _ _ (hs c1 c2 (c B) h))
      (sum6N_zero _ h0 (c B) (hc B (Nat.lt_succ_self B))) c (fun b hb => hc b (Nat.lt_succ_of_lt hb))

theorem lt_mul' (X Y c1 c2 : Nat) (h : X < Y) (hc : c1 ≤ c2) (hp : 0 < c2) : X * c1 < Y * c2 := by
  cases c2 with
  | zero => exact absurd hp (Nat.lt_irrefl 0)
  | succ c =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left X hc) (Nat.le.intro (k := c + d * (c + 1)) ?_)
    rw [← hd]; generalize X = x; lib_nat

theorem pw_step (B : Nat) : ∀ k, p 5 (10 * B + 1 + k) * p 6 B < p 6 (10 * B + 1 + k)
  | 0 => by
    induction B with
    | zero => decide
    | succ B ih =>
      have e : 10 * (B + 1) + 1 + 0 = (10 * B + 1 + 0) + 10 := by lib_nat
      rw [e, p_add 5 (10 * B + 1 + 0) 10, p_add 6 (10 * B + 1 + 0) 10]
      show p 5 (10 * B + 1 + 0) * p 5 10 * (p 6 B * 6) < p 6 (10 * B + 1 + 0) * p 6 10
      have e2 : p 5 (10 * B + 1 + 0) * p 5 10 * (p 6 B * 6) = p 5 (10 * B + 1 + 0) * p 6 B * (p 5 10 * 6) := by
        generalize p 5 (10 * B + 1 + 0) = x; generalize p 6 B = y; generalize p 5 10 = z; lib_nat
      rw [e2]
      exact lt_mul' _ _ _ _ ih (by decide) (by decide)
  | k + 1 => by
    show p 5 (10 * B + 1 + k) * 5 * p 6 B < p 6 (10 * B + 1 + k) * 6
    have e2 : p 5 (10 * B + 1 + k) * 5 * p 6 B = p 5 (10 * B + 1 + k) * p 6 B * 5 := by
      generalize p 5 (10 * B + 1 + k) = x; generalize p 6 B = y; lib_nat
    rw [e2]
    exact lt_mul' _ _ _ _ (pw_step B k) (by decide) (by decide)

/-- **Linear Davenport bound for Z_6^B** (van Emde Boas-Kruyswijk type, via Alford-Granville-Pomerance, Annals
    140 (1994) Thm 1.1, original checked): any n >= 10B + 1 vectors g_0..g_{n-1} of Z_6^B have a nonempty subset
    whose sum is 0 mod 6 in every coordinate. -/
theorem dav_lin (n B : Nat) (g : Nat → Nat → Nat) (hn : 10 * B + 1 ≤ n) :
    ∃ x, anyT x n = true ∧ allZ6 (fun b => sumG g x b n) B = true := by
  obtain ⟨a, ha⟩ := greedy g B n (fun _ => true)
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  have hlt : p 5 n * p 6 B < p 6 n := by rw [← hk]; exact pw_step B k
  have h1 : p 6 n * cntG (fun c => true && nc g B a c n) B < p 6 n :=
    Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.mul_le_mul_left _ (cntG_le B _))) hlt
  have h0 : cntG (fun c => true && nc g B a c n) B = 0 := by
    generalize cntG (fun c => true && nc g B a c n) B = R at h1
    cases R with
    | zero => rfl
    | succ r =>
      have : p 6 n ≤ p 6 n * (r + 1) := Nat.le.intro (k := p 6 n * r) (by generalize p 6 n = x; lib_nat)
      exact absurd (Nat.lt_of_le_of_lt this h1) (Nat.lt_irrefl _)
  apply dav_cover n B g a
  intro c hc
  have hz := cntG_zero_inv B (fun c => true && nc g B a c n)
    (fun c c' h => by show (true && nc g B a c n) = (true && nc g B a c' n); rw [nc_congrC g B a c c' h n]) h0 c hc
  obtain ⟨i, hi, he⟩ := nc_false g B a c n hz
  exact ⟨i, hi, by rw [chi_ex, zp_md, he]⟩

end LibAccDavLin

#print axioms LibAccDavLin.p
#print axioms LibAccDavLin.p_add
#print axioms LibAccDavLin.sum6N
#print axioms LibAccDavLin.sum6N_congr
#print axioms LibAccDavLin.cntG
#print axioms LibAccDavLin.cntG_congr
#print axioms LibAccDavLin.sum6N_le
#print axioms LibAccDavLin.cntG_le
#print axioms LibAccDavLin.sum6N_swap
#print axioms LibAccDavLin.sum6N_add
#print axioms LibAccDavLin.cntG_split
#print axioms LibAccDavLin.cntG_part
#print axioms LibAccDavLin.blt_false_le
#print axioms LibAccDavLin.blt_true_lt
#print axioms LibAccDavLin.pig6
#print axioms LibAccDavLin.add_rc
#print axioms LibAccDavLin.exS
#print axioms LibAccDavLin.chi_ex
#print axioms LibAccDavLin.exS_congr
#print axioms LibAccDavLin.nc
#print axioms LibAccDavLin.nc_congrA
#print axioms LibAccDavLin.nc_congrC
#print axioms LibAccDavLin.nc_false
#print axioms LibAccDavLin.greedy
#print axioms LibAccDavLin.sum6N_zero
#print axioms LibAccDavLin.cntG_zero_inv
#print axioms LibAccDavLin.lt_mul'
#print axioms LibAccDavLin.pw_step
#print axioms LibAccDavLin.dav_lin
