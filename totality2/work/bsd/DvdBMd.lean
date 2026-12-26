/-
  bsd/DvdBMd.lean — T39 goal BB-1c-2 (the divisibility test of the point count as an axiom-free remainder): the test
  dvdB q z = decide (z % q = 0) of stmt/bsdf/Curve (core Int.emod) agrees with the structural remainder md of
  lib/ModN on |z|:
      0 < q  ->  dvdB q z = Nat.beq (md q |z|) 0          (dvdB_md)
  which is the Boolean idvB of lib_shared/IntDvdB, so its soundness and completeness lemmas apply. The core Int.emod
  and Nat.mod lemmas use propext, so the proof unfolds Int.emod and Int.subNatNat and works with hand lemmas.
    dec0          decide (ofNat m = 0) = Nat.beq m 0
    mod_md        a % n = md n a                   (n > 0; hodge/ModHand)
    sub_succ, sub_self', sub_le0, add_sub_l', beq_ne      hand Nat subtraction facts
    snn_of        subNatNat m n = ofNat (m - n) when n - m = 0
    dvdB_md       the statement
  Lean 4 core plus stmt/bsdf/Curve, lib/ModN, hodge/ModHand, hodge/NegKernel. Proofs by hand.
-/
import stmt.bsdf.Curve
import lib.ModN
import hodge.ModHand
import hodge.NegKernel

namespace DvdBMd
open Open.BSDF LibMod

theorem dec0 : ∀ m : Nat, decide (Int.ofNat m = 0) = Nat.beq m 0
  | 0 => rfl
  | _ + 1 => rfl

/-- **The core remainder is the structural remainder.** -/
theorem mod_md (n : Nat) (hn : 0 < n) (a : Nat) : a % n = md n a := by
  have e : a = md n a + dv n a * n := (spec n a).trans (by lib_nat)
  calc a % n = (md n a + dv n a * n) % n := congrArg (fun z => z % n) e
    _ = md n a % n := ModHand.add_mul_mod' _ _ hn _
    _ = md n a := ModHand.mod_lt' _ _ (md_lt hn a)

theorem sub_succ : ∀ n m : Nat, (n + 1) - (m + 1) = n - m
  | _, 0 => rfl
  | n, m + 1 => congrArg Nat.pred (sub_succ n m)

theorem sub_self' : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (sub_succ n n).trans (sub_self' n)

theorem zero_sub' : ∀ b : Nat, 0 - b = 0
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (zero_sub' b)

theorem sub_le0 : ∀ a b : Nat, a - (a + b) = 0
  | 0, b => by
    rw [show 0 + b = b by lib_nat]
    exact zero_sub' b
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by lib_nat]
    exact (sub_succ a (a + b)).trans (sub_le0 a b)

theorem add_sub_l' : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by
    rw [show 0 + b = b by lib_nat]
    rfl
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by lib_nat]
    exact (sub_succ (a + b) a).trans (add_sub_l' a b)

theorem beq_ne : ∀ a d : Nat, Nat.beq a (a + (d + 1)) = false
  | 0, d => by
    rw [show 0 + (d + 1) = d + 1 by lib_nat]
    rfl
  | a + 1, d => by
    rw [show a + 1 + (d + 1) = (a + (d + 1)) + 1 by lib_nat]
    exact beq_ne a d

theorem snn_of (m n : Nat) (h : n - m = 0) : Int.subNatNat m n = Int.ofNat (m - n) := by
  unfold Int.subNatNat
  rw [h]

/-- **The point-count divisibility test is the structural remainder test.** -/
theorem dvdB_md (q : Nat) (hq : 0 < q) : ∀ z : Int, dvdB q z = Nat.beq (md q z.natAbs) 0
  | Int.ofNat a => by
    show decide (Int.ofNat (a % q) = 0) = Nat.beq (md q a) 0
    rw [mod_md q hq a]
    exact dec0 _
  | Int.negSucc m => by
    show decide (Int.subNatNat q (Nat.succ (m % q)) = 0) = Nat.beq (md q (m + 1)) 0
    rw [mod_md q hq m]
    show decide (Int.subNatNat q (md q m + 1) = 0) = Nat.beq (cond (Nat.beq (md q m + 1) q) 0 (md q m + 1)) 0
    have hl := md_lt hq m
    revert hl
    generalize md q m = k
    intro hl
    obtain ⟨d, hd⟩ := NegKernel.le_ex hl
    subst hd
    cases d with
    | zero =>
      show decide (Int.subNatNat (k + 1) (k + 1) = 0) = Nat.beq (cond (Nat.beq (k + 1) (k + 1)) 0 (k + 1)) 0
      rw [snn_of (k + 1) (k + 1) (sub_self' (k + 1)), sub_self' (k + 1), beq_self (k + 1)]
      rfl
    | succ d =>
      rw [snn_of (k + 1 + (d + 1)) (k + 1) (sub_le0 (k + 1) (d + 1)), add_sub_l' (k + 1) (d + 1),
        beq_ne (k + 1) d]
      rfl

end DvdBMd

#print axioms DvdBMd.dec0
#print axioms DvdBMd.mod_md
#print axioms DvdBMd.sub_succ
#print axioms DvdBMd.sub_self'
#print axioms DvdBMd.zero_sub'
#print axioms DvdBMd.sub_le0
#print axioms DvdBMd.add_sub_l'
#print axioms DvdBMd.beq_ne
#print axioms DvdBMd.snn_of
#print axioms DvdBMd.dvdB_md
