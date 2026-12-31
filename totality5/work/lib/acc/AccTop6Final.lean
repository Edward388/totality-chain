/-
  lib/acc/AccTop6Final.lean — T46 shared library, P vs NP cell 5' (round 682). **Wire lower bound for depth-2 MOD_6
  circuits with B unrestricted large gates computing the second count bit.** Pigeonhole over the weights of the large
  gates mod 6 (cls_pig): some repetition-free set K of positions with 6^B |K| >= n has all large-gate weights constant
  mod 6. With AccTop6Cls.cls_wire and d + 1 = |K| / 20: n^2 <= 36^B (40 D W + 19 n) (top6_final), where W counts the
  wires of the small gates (fan-in <= D). For B = O(1) this is W = Omega(n^2 / D).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Cls
import lib.acc.AccTop6WireC
namespace LibAccTop6Final
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (topsum Gate)
open LibAccTop6W (ndS nd rng rng_nd rng_lt rng_len)
open LibAccTop6A (fl mem_fl nd_fl)
open LibAccTop6Wire (wires)
open LibAccTop6Big (omega)
open LibAccTop6Cls (cls_wire)
open LibAccTop6 (le_cancel)
open LibMod (md)

theorem len_fl_cons (p : Nat → Bool) (u : Nat) (L : List Nat) :
    (fl p (u :: L)).length = cond (p u) 1 0 + (fl p L).length := by
  cases hu : p u with
  | true =>
    have e : fl p (u :: L) = u :: fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
    rw [e, List.length_cons, Nat.add_comm]; rfl
  | false =>
    have e : fl p (u :: L) = fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
    rw [e]; exact (Nat.zero_add _).symm

def cl6 (f : Nat → Nat) (r : Nat) (K : List Nat) : List Nat := fl (fun p => Nat.beq (md 6 (f p)) r) K

theorem one6 (v : Nat) (hv : v < 6) :
    cond (Nat.beq v 0) 1 0 + cond (Nat.beq v 1) 1 0 + cond (Nat.beq v 2) 1 0 + cond (Nat.beq v 3) 1 0
      + cond (Nat.beq v 4) 1 0 + cond (Nat.beq v 5) 1 0 = 1 := by
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | q + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 q))

theorem len6 (f : Nat → Nat) : ∀ K : List Nat,
    (cl6 f 0 K).length + (cl6 f 1 K).length + (cl6 f 2 K).length + (cl6 f 3 K).length
      + (cl6 f 4 K).length + (cl6 f 5 K).length = K.length
  | [] => rfl
  | u :: K => by
    have ih := len6 f K
    have h1 := one6 (md 6 (f u)) (LibMod.md_lt (Nat.succ_pos 5) _)
    unfold cl6 at ih ⊢
    rw [len_fl_cons, len_fl_cons, len_fl_cons, len_fl_cons, len_fl_cons, len_fl_cons, List.length_cons, ← ih]
    generalize cond (Nat.beq (md 6 (f u)) 0) 1 0 = a0 at h1 ⊢
    generalize cond (Nat.beq (md 6 (f u)) 1) 1 0 = a1 at h1 ⊢
    generalize cond (Nat.beq (md 6 (f u)) 2) 1 0 = a2 at h1 ⊢
    generalize cond (Nat.beq (md 6 (f u)) 3) 1 0 = a3 at h1 ⊢
    generalize cond (Nat.beq (md 6 (f u)) 4) 1 0 = a4 at h1 ⊢
    generalize cond (Nat.beq (md 6 (f u)) 5) 1 0 = a5 at h1 ⊢
    generalize (fl (fun p => Nat.beq (md 6 (f p)) 0) K).length = L0
    generalize (fl (fun p => Nat.beq (md 6 (f p)) 1) K).length = L1
    generalize (fl (fun p => Nat.beq (md 6 (f p)) 2) K).length = L2
    generalize (fl (fun p => Nat.beq (md 6 (f p)) 3) K).length = L3
    generalize (fl (fun p => Nat.beq (md 6 (f p)) 4) K).length = L4
    generalize (fl (fun p => Nat.beq (md 6 (f p)) 5) K).length = L5
    rw [← h1]; lib_nat

/-- One of six parts holds at least a sixth. -/
theorem big6 (a0 a1 a2 a3 a4 a5 N : Nat) (h : a0 + a1 + a2 + a3 + a4 + a5 = N) :
    N ≤ 6 * a0 ∨ N ≤ 6 * a1 ∨ N ≤ 6 * a2 ∨ N ≤ 6 * a3 ∨ N ≤ 6 * a4 ∨ N ≤ 6 * a5 := by
  cases Nat.lt_or_ge (6 * a0) N with
  | inr h0 => exact Or.inl h0
  | inl l0 =>
  cases Nat.lt_or_ge (6 * a1) N with
  | inr h1 => exact Or.inr (Or.inl h1)
  | inl l1 =>
  cases Nat.lt_or_ge (6 * a2) N with
  | inr h2 => exact Or.inr (Or.inr (Or.inl h2))
  | inl l2 =>
  cases Nat.lt_or_ge (6 * a3) N with
  | inr h3 => exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  | inl l3 =>
  cases Nat.lt_or_ge (6 * a4) N with
  | inr h4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  | inl l4 =>
  cases Nat.lt_or_ge (6 * a5) N with
  | inr h5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  | inl l5 =>
    exfalso
    have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l0 l1) l2) l3) l4) l5
    have e1 : 6 * a0 + 1 + (6 * a1 + 1) + (6 * a2 + 1) + (6 * a3 + 1) + (6 * a4 + 1) + (6 * a5 + 1)
        = 6 * N + 6 := by rw [← h]; lib_nat
    have e2 : N + N + N + N + N + N = 6 * N + 0 := by lib_nat
    rw [e1, e2] at s
    exact absurd (le_cancel _ _ _ s) (by decide)

theorem md6_small (r : Nat) (hr : r < 6) : md 6 r = r :=
  (LibMod.md_unique (q := 0) hr (by lib_nat)).1

/-- One residue class of a weight function: constant weight, at least a sixth of the list. -/
theorem split6 (f : Nat → Nat) (K : List Nat) (hK : nd K) :
    ∃ K' : List Nat, (∀ v, v ∈ K' → v ∈ K) ∧ nd K' ∧ K.length ≤ 6 * K'.length ∧
      ∃ w, ∀ p, p ∈ K' → md 6 (f p) = md 6 w := by
  have hl := len6 f K
  have pick : ∀ r, r < 6 → K.length ≤ 6 * (cl6 f r K).length → ∃ K' : List Nat, (∀ v, v ∈ K' → v ∈ K) ∧ nd K' ∧
      K.length ≤ 6 * K'.length ∧ ∃ w, ∀ p, p ∈ K' → md 6 (f p) = md 6 w := by
    intro r hr hle
    refine ⟨cl6 f r K, fun v hv => (mem_fl _ _ v hv).1, nd_fl _ _ hK, hle, r, fun p hp => ?_⟩
    rw [md6_small r hr]
    exact Nat.eq_of_beq_eq_true (mem_fl _ _ p hp).2
  cases big6 _ _ _ _ _ _ _ hl with
  | inl h => exact pick 0 (by decide) h
  | inr h => cases h with
    | inl h => exact pick 1 (by decide) h
    | inr h => cases h with
      | inl h => exact pick 2 (by decide) h
      | inr h => cases h with
        | inl h => exact pick 3 (by decide) h
        | inr h => cases h with
          | inl h => exact pick 4 (by decide) h
          | inr h => exact pick 5 (by decide) h

/-- **Pigeonhole: a weight class of all large gates holding a 6^B-th of the positions.** -/
theorem cls_pig : ∀ (Cb : List Gate) (K : List Nat), nd K →
    ∃ K' : List Nat, (∀ v, v ∈ K' → v ∈ K) ∧ nd K' ∧ K.length ≤ 6 ^ Cb.length * K'.length ∧
      ∀ g, g ∈ Cb → ∃ w, ∀ p, p ∈ K' → md 6 (omega g.1 p) = md 6 w
  | [], K, hK => ⟨K, fun _ h => h, hK, by rw [List.length_nil, Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _,
      fun _ h => nomatch h⟩
  | g :: Cb, K, hK => by
    obtain ⟨K1, s1, n1, l1, c1⟩ := cls_pig Cb K hK
    obtain ⟨K2, s2, n2, l2, w2, c2⟩ := split6 (omega g.1) K1 n1
    refine ⟨K2, fun v hv => s1 v (s2 v hv), n2, ?_, fun g' hg' => ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      refine Nat.le_trans l1 ?_
      have e : 6 ^ Cb.length * 6 * K2.length = 6 ^ Cb.length * (6 * K2.length) := by
        generalize 6 ^ Cb.length = P; lib_nat
      rw [e]
      exact Nat.mul_le_mul_left _ l2
    · cases hg' with
      | head => exact ⟨w2, c2⟩
      | tail _ hm =>
        obtain ⟨w, hw⟩ := c1 g' hm
        exact ⟨w, fun p hp => hw p (s2 p hp)⟩

/-- Arithmetic: k (d+1) <= 10 (d+1)^2 + E with 20 (d+1) <= k <= 20 (d+1) + 19 gives k^2 <= 40 E + 19 k. -/
theorem arith20 (j k E : Nat) (hw : j * k ≤ 10 * j * j + E) (h1 : 20 * j ≤ k) (h2 : k ≤ 20 * j + 19) :
    k * k ≤ 40 * E + 19 * k := by
  have hq : 2 * (10 * j * j) ≤ j * k := by
    have : 2 * (10 * j * j) = j * (20 * j) := by lib_nat
    rw [this]; exact Nat.mul_le_mul_left j h1
  have hA : j * k + j * k ≤ j * k + 2 * E := by
    have h3 : 2 * (j * k) ≤ 2 * (10 * j * j) + 2 * E := by
      have := Nat.mul_le_mul_left 2 hw
      rw [Nat.left_distrib] at this; exact this
    have e : j * k + j * k = 2 * (j * k) := by lib_nat
    rw [e]; exact Nat.le_trans h3 (Nat.add_le_add_right hq _)
  have hB : j * k ≤ 2 * E := le_cancel _ _ _ hA
  have hC : k * k ≤ (20 * j + 19) * k := Nat.mul_le_mul_right k h2
  rw [show (20 * j + 19) * k = 20 * (j * k) + 19 * k by lib_nat] at hC
  refine Nat.le_trans hC (Nat.add_le_add_right ?_ _)
  have := Nat.mul_le_mul_left 20 hB
  rw [show 20 * (2 * E) = 40 * E by lib_nat] at this; exact this

theorem split20 : ∀ n : Nat, ∃ j, 20 * j ≤ n ∧ n ≤ 20 * j + 19
  | 0 => ⟨0, Nat.le_refl _, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨j, h1, h2⟩ := split20 n
    cases Nat.lt_or_ge n (20 * j + 19) with
    | inl hl => exact ⟨j, Nat.le_trans h1 (Nat.le_succ n), Nat.succ_le_of_lt hl⟩
    | inr hg =>
      refine ⟨j + 1, Nat.succ_le_succ hg, ?_⟩
      show n + 1 ≤ 20 * j + 20 + 19
      exact Nat.le_trans (Nat.succ_le_succ h2) (Nat.add_le_add_left (show 19 + 1 ≤ 20 + 19 by decide) _)

theorem cnt_le : ∀ x : List Bool, cnt x ≤ x.length
  | [] => Nat.le_refl _
  | b :: x => by
    show cond b 1 0 + cnt x ≤ x.length + 1
    rw [Nat.add_comm]
    exact Nat.add_le_add (cnt_le x) (by cases b <;> decide)

/-- **n^2 <= 36^B (40 D W + 19 n): depth-2 MOD_6 circuits computing bit 1 of the count with B large gates of any
    fan-in and small gates of fan-in <= D and W wires in total.** -/
theorem top6_final (n D : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) :
    n * n ≤ 6 ^ Cb.length * 6 ^ Cb.length * (40 * (D * wires Cs) + 19 * n) := by
  obtain ⟨K, sK, nK, lK, cK⟩ := cls_pig Cb (rng n) (rng_nd n)
  rw [rng_len] at lK
  have hKlt : ∀ v, v ∈ K → v < n := fun v hv => rng_lt n v (sK v hv)
  have hk : K.length * K.length ≤ 40 * (D * wires Cs) + 19 * K.length := by
    obtain ⟨j, h1, h2⟩ := split20 K.length
    cases j with
    | zero =>
      exact Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.le_add_left _ _)
    | succ d =>
      exact arith20 (d + 1) K.length (D * wires Cs) (cls_wire n d D Cs Cb h hC hS hD K cK nK hKlt) h1 h2
  have hKn : K.length ≤ n := by
    rw [← LibAccTop6W.mask_cnt n K nK hKlt]
    exact Nat.le_trans (cnt_le (LibAccTop6W.mask n K)) (Nat.le_of_eq (LibAccTop6W.mask_len n K))
  generalize 6 ^ Cb.length = P at lK ⊢
  have e1 : n * n ≤ (P * K.length) * (P * K.length) := Nat.mul_le_mul lK lK
  have e2 : (P * K.length) * (P * K.length) = P * P * (K.length * K.length) := by lib_nat
  rw [e2] at e1
  refine Nat.le_trans e1 (Nat.mul_le_mul_left _ (Nat.le_trans hk (Nat.add_le_add_left (Nat.mul_le_mul_left 19 hKn) _)))

end LibAccTop6Final

#print axioms LibAccTop6Final.len_fl_cons
#print axioms LibAccTop6Final.cl6
#print axioms LibAccTop6Final.one6
#print axioms LibAccTop6Final.len6
#print axioms LibAccTop6Final.big6
#print axioms LibAccTop6Final.md6_small
#print axioms LibAccTop6Final.split6
#print axioms LibAccTop6Final.cls_pig
#print axioms LibAccTop6Final.arith20
#print axioms LibAccTop6Final.split20
#print axioms LibAccTop6Final.cnt_le
#print axioms LibAccTop6Final.top6_final
