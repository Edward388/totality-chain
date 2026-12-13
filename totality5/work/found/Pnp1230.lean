/-
  T330 piece 1230. found/Pnp1230 -- block maps by halving (route (a)-2, step (vii), PNP_MAP note 91
  progress 24, step S9 of the PPST segregator theorem, the concrete partitions: hf halves a number
  (own definition, no Nat division), sh e halves e times; sh is monotone (sh_mono), halving more
  times refines nothing (sh_add: sh (e + c) u = sh c (sh e u), so equal blocks at e stay equal at
  e + c), a block of sh e has at most 2^e members below N (sh_fiber), and the block numbers of the
  vertices below N are at most sh e N (sh_bound)).

  hf, sh; hf_mono, hf_inv, sh_mono, sh_add, ib_hf, cnt_add, e_two, sh_fiber, blockL_sh, sh_bound.
    * hf, sh; sh_mono, sh_add, sh_fiber, blockL_sh, sh_bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1229
import lib.Semi

namespace Found.Pnp1230

open Found.Pnp677 (beq_eq)
open Found.Pnp678 (beq_self)
open Found.Pnp1179 (pw)
open Found.Pnp1223 (ib cntB len_filt_rng)
open Found.Pnp1224 (blockL)
open Found.Pnp1225 (cnt_sum sum_le)

/-- Half, rounded down. -/
def hf : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => hf n + 1

/-- Halve e times. -/
def sh : Nat -> Nat -> Nat
  | 0, u => u
  | e + 1, u => hf (sh e u)

theorem hf_mono : forall a b, a <= b -> hf a <= hf b
  | 0, _, _ => Nat.zero_le _
  | 1, 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _, _ => Nat.zero_le _
  | _ + 2, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 2, 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | a + 2, b + 2, h => Nat.succ_le_succ (hf_mono a b (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

theorem hf_inv : forall n, n = hf n + hf n \/ n = hf n + hf n + 1
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl
  | n + 2 => by
    show n + 2 = hf n + 1 + (hf n + 1) \/ n + 2 = hf n + 1 + (hf n + 1) + 1
    have e : hf n + 1 + (hf n + 1) = hf n + hf n + 2 := by
      rw [Nat.add_assoc, Nat.add_comm 1 (hf n + 1), Nat.add_assoc, Nat.add_assoc]
    rw [e]
    cases hf_inv n with
    | inl h => exact Or.inl (congrArg (fun z => z + 2) h)
    | inr h => exact Or.inr ((congrArg (fun z => z + 2) h).trans rfl)

theorem sh_mono : forall e a b, a <= b -> sh e a <= sh e b
  | 0, _, _, h => h
  | e + 1, a, b, h => hf_mono _ _ (sh_mono e a b h)

theorem sh_add (e : Nat) : forall c u, sh (e + c) u = sh c (sh e u)
  | 0, _ => rfl
  | c + 1, u => by
    show hf (sh (e + c) u) = hf (sh c (sh e u))
    rw [sh_add e c u]

/-- Halving hits X only from 2X or 2X + 1. -/
theorem ib_hf (a X : Nat) : ib (Nat.beq (hf a) X) <= ib (Nat.beq a (X + X)) + ib (Nat.beq a (X + X + 1)) := by
  cases e : Nat.beq (hf a) X with
  | false => exact Nat.zero_le _
  | true =>
    have h := beq_eq _ _ e
    cases hf_inv a with
    | inl l =>
      have k : Nat.beq a (X + X) = true := by rw [l, h]; exact beq_self _
      rw [k]; exact Nat.le_add_right _ _
    | inr r =>
      have k : Nat.beq a (X + X + 1) = true := by rw [r, h]; exact beq_self _
      rw [k]; exact Nat.le_add_left _ _

theorem cnt_add (p q1 q2 : Nat -> Bool) (h : forall u, ib (p u) <= ib (q1 u) + ib (q2 u)) :
    forall N, cntB p N <= cntB q1 N + cntB q2 N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    show cntB p N + ib (p N) <= cntB q1 N + ib (q1 N) + (cntB q2 N + ib (q2 N))
    rw [Found.Pnp1225.ex4]
    exact Nat.add_le_add (cnt_add p q1 q2 h N) (h N)

theorem e_two (a : Nat) : a + a = 2 * a := by lib_nat

/-- A block of sh e has at most 2^e members below N. -/
theorem sh_fiber (N : Nat) : forall e X, cntB (fun u => Nat.beq (sh e u) X) N <= pw 2 e
  | 0, X => by
    show cntB (fun u => Nat.beq u X) N <= 1
    exact (Found.Pnp1225.cnt_le1 _ (fun a b ha hb hl => by
      rw [beq_eq _ _ ha, beq_eq _ _ hb] at hl; exact Nat.lt_irrefl X hl) N).1
  | e + 1, X => by
    show cntB (fun u => Nat.beq (hf (sh e u)) X) N <= 2 * pw 2 e
    rw [<- e_two]
    exact Nat.le_trans (cnt_add _ _ _ (fun u => ib_hf (sh e u) X) N)
      (Nat.add_le_add (sh_fiber N e (X + X)) (sh_fiber N e (X + X + 1)))

theorem blockL_sh (N e X : Nat) : (blockL (sh e) N X).length <= pw 2 e := by
  show (Found.Pnp1223.filt (fun b => Nat.beq (sh e b) X) (Found.Pnp1223.rng N)).length <= pw 2 e
  rw [len_filt_rng]
  exact sh_fiber N e X

theorem sh_bound (e N u : Nat) (h : u < N) : sh e u < sh e N + 1 :=
  Nat.lt_succ_of_le (sh_mono e u N (Nat.le_of_lt h))

end Found.Pnp1230
#print axioms Found.Pnp1230.hf_mono
#print axioms Found.Pnp1230.hf_inv
#print axioms Found.Pnp1230.sh_mono
#print axioms Found.Pnp1230.sh_add
#print axioms Found.Pnp1230.ib_hf
#print axioms Found.Pnp1230.cnt_add
#print axioms Found.Pnp1230.e_two
#print axioms Found.Pnp1230.sh_fiber
#print axioms Found.Pnp1230.blockL_sh
#print axioms Found.Pnp1230.sh_bound
