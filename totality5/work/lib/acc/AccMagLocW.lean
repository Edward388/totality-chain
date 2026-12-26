/-
  lib/acc/AccMagLocW.lean — T46 shared library, P vs NP cell 5' (hardness magnification): the exact fork between
  "the Williams lower bound localizes" and "no method localizes it", as statements over a target family.
    up_mono, lb_mono      UpLoc grows and LBloc shrinks with the size and fan-in parameters
    self_up               a target that reads only its first n variables (JuntaG L n) has an oracle formula of size 1
                          and oracle fan-in n (the oracle is the target itself)
    nec_fanin             so a localized lower bound LBloc L s l with 1 ≤ s forces l < n: "no method localizes"
                          can only hold below the input length
    NoLocW, LocW          for a target family Ln (input length m n), size S n, fan-in l n:
                            NoLocW  every oracle fails at every length (every oracle formula is wrong somewhere)
                            LocW    at infinitely many lengths some oracle formula is right
    fork_excl             NoLocW → ¬ LocW
    noloc_nec             NoLocW with 1 ≤ S n forces l n < m n at every length
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocal

namespace LibAccMagLocW
open Found.Pnp815 LibAccMagLocal

theorem up_mono (L : (Nat → Bool) → Bool) {s s' l l' : Nat} (hs : s ≤ s') (hl : l ≤ l') (h : UpLoc L s l) :
    UpLoc L s' l' :=
  match h with
  | ⟨O, g, h1, h2, h3⟩ => ⟨O, g, Nat.le_trans h1 hs, Nat.le_trans h2 hl, h3⟩

theorem lb_mono (L : (Nat → Bool) → Bool) {s s' l l' : Nat} (hs : s' ≤ s) (hl : l' ≤ l) (h : LBloc L s l) :
    LBloc L s' l' :=
  fun O g h1 h2 => h O g (Nat.le_trans h1 hs) (Nat.le_trans h2 hl)

/-- L reads only its first n variables. -/
def JuntaG (L : (Nat → Bool) → Bool) (n : Nat) : Prop := ∃ G : List Bool → Bool, ∀ x, L x = G (blk x 0 n)

/-- **The target is its own local oracle.** -/
theorem self_up (L : (Nat → Bool) → Bool) (n : Nat) (hJ : JuntaG L n) : UpLoc L 1 n :=
  match hJ with
  | ⟨G, hG⟩ => ⟨G, .orc (varsF 0 n),
      by show szOL (varsF 0 n) + 1 ≤ 1; rw [sz_vars]; exact Nat.le_refl 1,
      by show Nat.max (lenOL (varsF 0 n)) (fiOL (varsF 0 n)) ≤ n; rw [len_vars, fi_vars]
         exact LibAccModelTr.max_le' (Nat.le_refl n) (Nat.zero_le n),
      fun x => by show G (valO G x (varsF 0 n)) = L x; rw [val_vars]; exact (hG x).symm⟩

/-- **A localized lower bound needs oracle fan-in below the input length.** -/
theorem nec_fanin (L : (Nat → Bool) → Bool) (n s l : Nat) (hJ : JuntaG L n) (hs : 1 ≤ s) (hB : LBloc L s l) :
    l < n :=
  match Nat.lt_or_ge l n with
  | Or.inl h => h
  | Or.inr h => absurd hB (barrier L s l (up_mono L hs h (self_up L n hJ)))

/-- every oracle fails at every length. -/
def NoLocW (Ln : Nat → (Nat → Bool) → Bool) (S l : Nat → Nat) : Prop := ∀ n, LBloc (Ln n) (S n) (l n)

/-- at infinitely many lengths some oracle formula is right. -/
def LocW (Ln : Nat → (Nat → Bool) → Bool) (S l : Nat → Nat) : Prop := ∀ N, ∃ n, N ≤ n ∧ UpLoc (Ln n) (S n) (l n)

/-- **The two sides of the fork exclude each other.** -/
theorem fork_excl (Ln : Nat → (Nat → Bool) → Bool) (S l : Nat → Nat) (h : NoLocW Ln S l) : ¬ LocW Ln S l :=
  fun hL => match hL 0 with
  | ⟨n, _, hU⟩ => barrier (Ln n) (S n) (l n) hU (h n)

/-- **What "no method localizes" requires of the parameters.** -/
theorem noloc_nec (Ln : Nat → (Nat → Bool) → Bool) (S l m : Nat → Nat) (hJ : ∀ n, JuntaG (Ln n) (m n))
    (hS : ∀ n, 1 ≤ S n) (h : NoLocW Ln S l) : ∀ n, l n < m n :=
  fun n => nec_fanin (Ln n) (m n) (S n) (l n) (hJ n) (hS n) (h n)

end LibAccMagLocW

#print axioms LibAccMagLocW.up_mono
#print axioms LibAccMagLocW.lb_mono
#print axioms LibAccMagLocW.self_up
#print axioms LibAccMagLocW.nec_fanin
#print axioms LibAccMagLocW.fork_excl
#print axioms LibAccMagLocW.noloc_nec
