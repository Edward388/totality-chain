/-
  lib/acc/AccW5Mod5.lean — T46 shared library (P vs NP cell 5' round 1714, projection MOD_5 -> W5L). The width-5
  instance cyc x whose layer l is the 5-cycle c -> c+1 when x l is on and the identity otherwise has reachability
  from 0 to b exactly when the number of ones among the first n bits is b mod 5 (w5_mod5). So any circuit for the
  25 reachability bits of n layers gives one for MOD_5 of n bits by fixing the wires of each layer to x l or its
  constants: lower bounds for MOD_5 transfer to W5L.
    cyc, ed_cyc, beq_symm, orN_first, md5_zero, w5_mod5
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Mask
import lib.acc.AccW5SplitG

namespace LibAccW5Mod5
set_option autoImplicit false
open LibMod (md dv md_unique)
open LibAccDep2Sep (gsum)
open LibAccW5Reach (orN ed rch orN_congr lt25)
open LibAccW5Split (bI)

/-- the cyclic instance: layer l is the 5-cycle when x l, else the identity. -/
def cyc (x : Nat → Bool) : Nat → Bool := fun t =>
  cond (x (dv 25 t)) (Nat.beq (md 5 (dv 5 (md 25 t) + 1)) (md 5 t)) (Nat.beq (dv 5 (md 25 t)) (md 5 t))

theorem ed_cyc (x : Nat → Bool) (l c b : Nat) (hc : c < 5) (hb : b < 5) :
    ed (cyc x) l c b = cond (x l) (Nat.beq (md 5 (c + 1)) b) (Nat.beq c b) := by
  have u1 := md_unique (lt25 c b hc hb) (show 25 * l + 5 * c + b = 25 * l + (5 * c + b) by lib_nat)
  have u2 := md_unique hb (show 5 * c + b = 5 * c + b from rfl)
  have u3 : md 5 (25 * l + 5 * c + b) = b :=
    (md_unique hb (show 25 * l + 5 * c + b = 5 * (5 * l + c) + b by lib_nat)).1
  show cond (x (dv 25 (25 * l + 5 * c + b))) (Nat.beq (md 5 (dv 5 (md 25 (25 * l + 5 * c + b)) + 1)) (md 5 (25 * l + 5 * c + b)))
    (Nat.beq (dv 5 (md 25 (25 * l + 5 * c + b))) (md 5 (25 * l + 5 * c + b))) = _
  rw [u1.2, u1.1, u2.2, u3]

theorem beq_symm (a c : Nat) : Nat.beq a c = Nat.beq c a := by
  cases e : Nat.beq a c with
  | true => rw [Nat.eq_of_beq_eq_true e, LibAccW5Mask.beq_self]
  | false =>
    cases e2 : Nat.beq c a with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true e2, LibAccW5Mask.beq_self] at e; exact Bool.noConfusion e

theorem orN_first (a k : Nat) (g : Nat → Bool) (ha : a < k) : orN (fun c => Nat.beq a c && g c) k = g a := by
  rw [orN_congr _ (fun c => g c && Nat.beq c a) k (fun c _ => by
    show (Nat.beq a c && g c) = (g c && Nat.beq c a)
    rw [beq_symm a c]; cases Nat.beq c a <;> cases g c <;> rfl)]
  exact LibAccW5Mask.orN_pick g a k ha

theorem md5_zero : md 5 0 = 0 := (md_unique (Nat.succ_pos 4) (show 0 = 5 * 0 + 0 from rfl)).1

/-- **MOD_5 is a projection of W5L.** -/
theorem w5_mod5 (x : Nat → Bool) : ∀ n b, b < 5 →
    rch (cyc x) n 0 b = Nat.beq (md 5 (gsum (fun t => bI (x t)) n)) b
  | 0, b, _ => by show Nat.beq 0 b = Nat.beq (md 5 0) b; rw [md5_zero]
  | n + 1, b, hb => by
    show orN (fun c => rch (cyc x) n 0 c && ed (cyc x) n c b) 5 =
      Nat.beq (md 5 (gsum (fun t => bI (x t)) n + bI (x n))) b
    have ha : md 5 (gsum (fun t => bI (x t)) n) < 5 := LibMod.md_lt (Nat.succ_pos 4) _
    rw [orN_congr _ (fun c => Nat.beq (md 5 (gsum (fun t => bI (x t)) n)) c && ed (cyc x) n c b) 5
      (fun c hc => by rw [w5_mod5 x n c hc]), orN_first _ 5 _ ha, ed_cyc x n _ b ha hb]
    cases x n with
    | true =>
      show Nat.beq (md 5 (md 5 (gsum (fun t => bI (x t)) n) + 1)) b = Nat.beq (md 5 (gsum (fun t => bI (x t)) n + 1)) b
      rw [LibMod.md_add_l (Nat.succ_pos 4)]
    | false => rfl

end LibAccW5Mod5

#print axioms LibAccW5Mod5.ed_cyc
#print axioms LibAccW5Mod5.beq_symm
#print axioms LibAccW5Mod5.orN_first
#print axioms LibAccW5Mod5.md5_zero
#print axioms LibAccW5Mod5.w5_mod5
