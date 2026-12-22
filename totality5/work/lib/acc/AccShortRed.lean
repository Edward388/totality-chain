/-
  lib/acc/AccShortRed.lean — T46 shared library, P vs NP cell 5' (round 17, red_nu / tl_cross of work/PNP_MAG.md):
  a short non-uniform reduction to a language with small nondeterministic ACC0 formulas gives the source language small
  nondeterministic ACC0 formulas. A language M has a nondeterministic formula G on N input bits when
  M y = true ↔ ∃ w, G (y below N, w from N on) = true (MCSP has one of size about N·poly(s): guess the small formula).
    short_red_nsize   reduction bits r j (formulas of at most d nodes, reading x below N) with V x = M (r(x)) and a
                      nondeterministic formula G for M  ⇒  V has a nondeterministic formula of at most d·nodes(G) nodes
  Reading for tl_cross: a reduction that writes the whole computation of V has length N ≥ T and is blocked by tl_cross;
  a short reduction (N = m^(1+o(1))) is not blocked by length, but exists only if V has nondeterministic formulas of size
  m^(1+o(1))·poly(s) (statement nsize_V of PNP_MAG). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Sum

namespace LibAccShortRed
open Found.Pnp815 LibAccAFSubst LibAccCompAmp LibAccNechCount

/-- the assignment that reads y below N and w from N on. -/
def mixN (N : Nat) (y w : Nat → Bool) (p : Nat) : Bool := cond (Nat.blt p N) (y p) (w p)

def sig (N : Nat) (r : Nat → AF) (p : Nat) : AF := cond (Nat.blt p N) (r p) (.var p)

theorem ev_sig (N : Nat) (r : Nat → AF) (x w : Nat → Bool)
    (hr : ∀ j x x', (∀ p, Nat.blt p N = true → x p = x' p) → evA x (r j) = evA x' (r j)) (p : Nat) :
    evA (mixN N x w) (sig N r p) = mixN N (fun j => evA x (r j)) w p := by
  unfold sig mixN
  cases h : Nat.blt p N with
  | true =>
    show evA (fun q => cond (Nat.blt q N) (x q) (w q)) (r p) = evA x (r p)
    exact hr p _ _ (fun q hq => by show cond (Nat.blt q N) (x q) (w q) = x q; rw [hq]; rfl)
  | false =>
    show cond (Nat.blt p N) (x p) (w p) = w p
    rw [h]; rfl

theorem nd_var_le (d : Nat) (hd : 1 ≤ d) (N : Nat) (r : Nat → AF) (hrd : ∀ j, ndA (r j) ≤ d) (p : Nat) :
    ndA (sig N r p) ≤ d := by
  unfold sig
  cases Nat.blt p N with
  | true => exact hrd p
  | false => exact hd

/-- **Short reductions transfer nondeterministic formulas.** -/
theorem short_red_nsize (N d : Nat) (hd : 1 ≤ d) (M V : (Nat → Bool) → Bool) (G : AF)
    (hM : ∀ y, M y = true ↔ ∃ w : Nat → Bool, evA (mixN N y w) G = true)
    (r : Nat → AF) (hrd : ∀ j, ndA (r j) ≤ d)
    (hr : ∀ j x x', (∀ p, Nat.blt p N = true → x p = x' p) → evA x (r j) = evA x' (r j))
    (hV : ∀ x, V x = M (fun j => evA x (r j))) :
    ∃ G' : AF, ndA G' ≤ d * ndA G ∧ ∀ x, V x = true ↔ ∃ w : Nat → Bool, evA (mixN N x w) G' = true := by
  refine ⟨subA (sig N r) G, nd_subC (sig N r) d hd (nd_var_le d hd N r hrd) G, fun x => ?_⟩
  have key : ∀ w, evA (mixN N x w) (subA (sig N r) G) = evA (mixN N (fun j => evA x (r j)) w) G := fun w => by
    rw [ev_sub]
    exact LibAccCompose.ev_congr _ _ (fun p => ev_sig N r x w hr p) G
  rw [hV]
  exact Iff.trans (hM _) ⟨fun ⟨w, hw⟩ => ⟨w, by rw [key]; exact hw⟩, fun ⟨w, hw⟩ => ⟨w, by rw [← key]; exact hw⟩⟩

end LibAccShortRed

#print axioms LibAccShortRed.ev_sig
#print axioms LibAccShortRed.nd_var_le
#print axioms LibAccShortRed.short_red_nsize
