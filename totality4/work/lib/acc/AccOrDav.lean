/-
  lib/acc/AccOrDav.lean — T46 shared library, P vs NP cell 5' (round 454, wall W60: OR needs no size condition).
  With OR as the target, the separating-set argument needs only a nonempty zero-sum subset (no |a| mod q condition):
  if an output Out is determined by s linear forms mod 6 of the input and Out separates every nonzero input from the
  zero input (OR-like), then n < (2s+1)(s+1) (or_forms, by AccUDav6.udav6 on the coefficient vectors of the inputs).
  For MOD_6 DAG circuits of any depth with arbitrary gate functions (AccDagFan model) computing OR_n with s gates this
  gives n < (2s+1)(s+1), i.e. s = Omega(sqrt n) (or_dag). Block bridge: sw over K blocks of length s+1 is the nested
  natS sum (sw_natS, sw_blocks); the block input bx is placed with dv/md (xB, xB_at, xB_out).
    sw_false, sw_natS, natS_mul, sw_blocks, xB, xB_at, xB_out, sw_tail, natS_eq, dc_term, or_forms, anyB, anyB_true,
    anyB_false, or_dag
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUDav6
import lib.acc.AccSignQ
namespace LibAccOrDav
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDepModP (natS)
open LibAccSDav6 (natS_app)
open LibAccDagFan (DG vecD)

theorem sw_false (a : Nat → Nat) : ∀ e, sw a (fun _ => false) e = 0
  | 0 => rfl
  | e + 1 => by show sw a (fun _ => false) e + 0 = 0; rw [sw_false a e]

/-- sw is the natS sum of its terms. -/
theorem sw_natS (a : Nat → Nat) (x : Nat → Bool) : ∀ L,
    sw a x L = natS (fun t => cond (x t) (a t) 0) (LibSum.rng L)
  | 0 => rfl
  | L + 1 => by
    show sw a x L + cond (x L) (a L) 0 = natS (fun t => cond (x t) (a t) 0) (LibSum.rng L ++ [L])
    rw [natS_app, sw_natS a x L]
    have e : natS (fun t => cond (x t) (a t) 0) [L] = cond (x L) (a L) 0 := Nat.add_zero _
    rw [e]

theorem natS_mul (c : Nat) (f : Nat → Nat) : ∀ l : List Nat, c * natS f l = natS (fun t => c * f t) l
  | [] => Nat.mul_zero c
  | a :: l => by
    show c * (f a + natS f l) = c * f a + natS (fun t => c * f t) l
    rw [Nat.left_distrib, natS_mul c f l]

/-- sw over K blocks of length S. -/
theorem sw_blocks (a : Nat → Nat) (x : Nat → Bool) (S : Nat) : ∀ K,
    sw a x (K * S) = natS (fun b => sw (fun t => a (b * S + t)) (fun t => x (b * S + t)) S) (LibSum.rng K)
  | 0 => by show sw a x (0 * S) = 0; rw [Nat.zero_mul]; rfl
  | K + 1 => by
    have e : (K + 1) * S = K * S + S := Nat.succ_mul K S
    rw [e, LibAccSignQ.sw_add a x (K * S) S, sw_blocks a x S K]
    show _ = natS (fun b => sw (fun t => a (b * S + t)) (fun t => x (b * S + t)) S) (LibSum.rng K ++ [K])
    rw [natS_app]
    have e2 : natS (fun b => sw (fun t => a (b * S + t)) (fun t => x (b * S + t)) S) [K]
        = sw (fun t => a (K * S + t)) (fun t => x (K * S + t)) S := Nat.add_zero _
    rw [e2]

/-- The input with block values bx on the first K blocks of length S + 1. -/
def xB (S K : Nat) (bx : Nat → Nat → Bool) (j : Nat) : Bool :=
  Nat.blt j (K * (S + 1)) && bx (dv (S + 1) j) (md (S + 1) j)

theorem xB_at (S K : Nat) (bx : Nat → Nat → Bool) (b t : Nat) (hb : b < K) (ht : t < S + 1) :
    xB S K bx (b * (S + 1) + t) = bx b t := by
  have hu := md_unique ht (show b * (S + 1) + t = (S + 1) * b + t by lib_nat)
  have hl : b * (S + 1) + t < K * (S + 1) := by
    have h1 : b * (S + 1) + t < b * (S + 1) + (S + 1) := Nat.add_lt_add_left ht _
    have h2 : b * (S + 1) + (S + 1) = (b + 1) * (S + 1) := (Nat.succ_mul b (S + 1)).symm
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hb)
  show (Nat.blt (b * (S + 1) + t) (K * (S + 1)) && bx (dv (S + 1) (b * (S + 1) + t)) (md (S + 1) (b * (S + 1) + t))) = bx b t
  rw [LibAccSignQ.blt_lt hl, hu.1, hu.2]; rfl

theorem xB_out (S K : Nat) (bx : Nat → Nat → Bool) (e : Nat) : xB S K bx (K * (S + 1) + e) = false := by
  show (Nat.blt (K * (S + 1) + e) (K * (S + 1)) && _) = false
  rw [LibAccSignQ.blt_ge]; rfl

/-- Beyond the blocks the input is zero. -/
theorem sw_tail (a : Nat → Nat) (S K : Nat) (bx : Nat → Nat → Bool) (n : Nat) (hn : K * (S + 1) ≤ n) :
    sw a (xB S K bx) n = sw a (xB S K bx) (K * (S + 1)) := by
  obtain ⟨e, he⟩ := Nat.le.dest hn
  rw [← he, LibAccSignQ.sw_add a _ (K * (S + 1)) e]
  have z : sw (fun t => a (K * (S + 1) + t)) (fun t => xB S K bx (K * (S + 1) + t)) e = 0 := by
    rw [sw_congr _ _ (fun _ => false) e (fun t _ => xB_out S K bx t)]
    exact sw_false _ e
  rw [z, Nat.add_zero]

theorem natS_eq (f g : Nat → Nat) : ∀ N, (∀ a, a < N → f a = g a) → natS f (LibSum.rng N) = natS g (LibSum.rng N)
  | 0, _ => rfl
  | N + 1, h => by
    show natS f (LibSum.rng N ++ [N]) = natS g (LibSum.rng N ++ [N])
    rw [natS_app, natS_app, natS_eq f g N (fun a ha => h a (Nat.lt_succ_of_lt ha))]
    have e1 : natS f [N] = f N := Nat.add_zero _
    have e2 : natS g [N] = g N := Nat.add_zero _
    rw [e1, e2, h N (Nat.lt_succ_self N)]

theorem dc_term (u v a : Nat) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    cond (!(Nat.beq (u * v) 0)) a 0 = u * (v * a) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rw [Nat.zero_mul (0 * a)]; rfl
  · rw [Nat.zero_mul (1 * a)]; rfl
  · rw [Nat.zero_mul a, Nat.mul_zero 1]; rfl
  · rw [Nat.one_mul (1 * a), Nat.one_mul a]; rfl

/-- **OR-like outputs of s forms mod 6 need n < (2s+1)(s+1).** -/
theorem or_forms (s n : Nat) (A : Nat → Nat → Nat) (hn : (2 * s + 1) * (s + 1) ≤ n) (Out : (Nat → Bool) → Bool)
    (hsep : ∀ x, (∃ j, j < n ∧ x j = true) → Out x ≠ Out (fun _ => false))
    (hinv : ∀ x y, (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  obtain ⟨C, d, hC, hd, ⟨b0, hb0, hdb, t0, ht0, hct⟩, hz⟩ := LibAccUDav6.udav6 s (fun j i => A i j)
  let bx : Nat → Nat → Bool := fun b t => !(Nat.beq (d b * C b t) 0)
  have d01 : ∀ b, d b = 0 ∨ d b = 1 := fun b => by
    match d b, hd b with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | k + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
  have c01 : ∀ b, b < 2 * s + 1 → ∀ t, C b t = 0 ∨ C b t = 1 := fun b hb t => by
    match C b t, hC b hb t with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | k + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
  refine hsep (xB s (2 * s + 1) bx) ⟨b0 * (s + 1) + t0, ?_, ?_⟩ ?_
  · have h1 : b0 * (s + 1) + t0 < (b0 + 1) * (s + 1) := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left ht0 _
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hb0) hn)
  · rw [xB_at s (2 * s + 1) bx b0 t0 hb0 ht0]
    show (!(Nat.beq (d b0 * C b0 t0) 0)) = true
    rcases d01 b0 with e | e
    · exact absurd e hdb
    rcases c01 b0 hb0 t0 with f | f
    · exact absurd f hct
    rw [e, f]; rfl
  apply hinv
  intro i hi
  rw [sw_tail (A i) s (2 * s + 1) bx n hn, sw_blocks, sw_false]
  have blk : ∀ b, b < 2 * s + 1 →
      sw (fun t => A i (b * (s + 1) + t)) (fun t => xB s (2 * s + 1) bx (b * (s + 1) + t)) (s + 1)
        = d b * natS (fun t => C b t * A i (b * (s + 1) + t)) (LibSum.rng (s + 1)) := by
    intro b hb
    rw [sw_congr _ _ (fun t => bx b t) (s + 1) (fun t ht => xB_at s (2 * s + 1) bx b t hb ht), sw_natS, natS_mul]
    apply natS_eq
    intro t _
    exact dc_term (d b) (C b t) _ (d01 b) (c01 b hb t)
  rw [natS_eq _ _ (2 * s + 1) blk]
  exact hz i hi

def anyB (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => anyB x n || x n

theorem anyB_true (x : Nat → Bool) : ∀ n j, j < n → x j = true → anyB x n = true
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h, hx => by
    show (anyB x n || x n) = true
    match Nat.lt_or_ge j n with
    | .inl l => rw [anyB_true x n j l hx]; rfl
    | .inr g =>
      have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← e, hx, Bool.or_true]

theorem anyB_false : ∀ n, anyB (fun _ => false) n = false
  | 0 => rfl
  | n + 1 => by show (anyB (fun _ => false) n || false) = false; rw [anyB_false n]; rfl

/-- **A MOD_6 circuit (any depth, any gate functions) with s gates computing OR_n has n < (2s+1)(s+1).** -/
theorem or_dag (n : Nat) (C : Nat → DG) (s o : Nat)
    (hc : ∀ x : Nat → Bool, vecD n x C s o = cond (anyB x n) 1 0) : n < (2 * s + 1) * (s + 1) := by
  match Nat.lt_or_ge n ((2 * s + 1) * (s + 1)) with
  | .inl h => exact h
  | .inr h =>
    exfalso
    apply or_forms s n (fun i => (C i).1) h (fun x => Nat.beq (vecD n x C s o) 1)
    · intro x ⟨j, hj, hx⟩
      rw [hc x, hc (fun _ => false), anyB_true x n j hj hx, anyB_false n]
      decide
    · intro x y hxy
      rw [LibAccSignDag.vec_eq n x y C s hxy s (Nat.le_refl s) o]

end LibAccOrDav

#print axioms LibAccOrDav.sw_false
#print axioms LibAccOrDav.sw_natS
#print axioms LibAccOrDav.natS_mul
#print axioms LibAccOrDav.sw_blocks
#print axioms LibAccOrDav.xB_at
#print axioms LibAccOrDav.xB_out
#print axioms LibAccOrDav.sw_tail
#print axioms LibAccOrDav.natS_eq
#print axioms LibAccOrDav.dc_term
#print axioms LibAccOrDav.or_forms
#print axioms LibAccOrDav.anyB_true
#print axioms LibAccOrDav.anyB_false
#print axioms LibAccOrDav.or_dag
