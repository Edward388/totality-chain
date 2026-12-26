/-
  lib/acc/AccRowSig.lean — T46 shared library, P vs NP cell 5' (round 472, wall W62a: rows of a depth-2 MOD_6 circuit).
  Split the inputs by P into a row part y (P j) and a column part z (mixA). For a depth-2 circuit C2 (gate g reads
  a g mod 6 and emits h g, the top reads the sum mod 6 through any map T), call g row-only (isA: zero weights mod 6 off
  P) or column-only (isB: zero weights mod 6 on P), else two-sided. Two row inputs y, y' with the same signature — the
  row-only part of the sum mod 6 and the row part mod 6 of every two-sided gate — give the same value for every
  column input z (row_sig). So the number of distinct rows is at most 6^(c+1), c = number of two-sided gates.
    mixA, aP, aN, C2, mix_term, sw_mixA, sw_aN_zero, sw_aP_zero, cond_split, row_sig
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkZsQPart
namespace LibAccRowSig
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccBlkZsQPart (sw_md6)

def mixA (P : Nat → Bool) (y z : Nat → Bool) : Nat → Bool := fun j => cond (P j) (y j) (z j)
def aP (P : Nat → Bool) (a : Nat → Nat) : Nat → Nat := fun j => cond (P j) (a j) 0
def aN (P : Nat → Bool) (a : Nat → Nat) : Nat → Nat := fun j => cond (P j) 0 (a j)

/-- a depth-2 MOD_6 circuit: gates (a g, h g), top map T on the sum mod 6. -/
def C2 (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md 6 (gsum (fun g => h g (md 6 (sw (a g) x n))) r))

theorem mix_term (p u v : Bool) (c : Nat) :
    cond (cond p u v) c 0 = cond u (cond p c 0) 0 + cond v (cond p 0 c) 0 := by
  cases p <;> cases u <;> cases v <;> first | rfl | exact (Nat.zero_add _).symm

theorem sw_mixA (P : Nat → Bool) (a : Nat → Nat) (y z : Nat → Bool) : ∀ n,
    sw a (mixA P y z) n = sw (aP P a) y n + sw (aN P a) z n
  | 0 => rfl
  | n + 1 => by
    show sw a (mixA P y z) n + cond (cond (P n) (y n) (z n)) (a n) 0
      = sw (aP P a) y n + cond (y n) (cond (P n) (a n) 0) 0 + (sw (aN P a) z n + cond (z n) (cond (P n) 0 (a n)) 0)
    rw [sw_mixA P a y z n, mix_term (P n) (y n) (z n) (a n)]
    exact Nat.add_add_add_comm _ _ _ _

theorem sw_aN_zero (P : Nat → Bool) (a : Nat → Nat) (z : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → P j = false → md 6 (a j) = 0) : md 6 (sw (aN P a) z n) = 0 :=
  sw_md6 _ z n (fun j hj _ => by
    show md 6 (cond (P j) 0 (a j)) = 0
    cases hp : P j
    · exact h j hj hp
    · rfl)

theorem sw_aP_zero (P : Nat → Bool) (a : Nat → Nat) (y : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → P j = true → md 6 (a j) = 0) : md 6 (sw (aP P a) y n) = 0 :=
  sw_md6 _ y n (fun j hj _ => by
    show md 6 (cond (P j) (a j) 0) = 0
    cases hp : P j
    · rfl
    · exact h j hj hp)

theorem cond_split (b : Bool) (u v : Nat) : cond b u v = cond b u 0 + cond b 0 v := by
  cases b
  · exact (Nat.zero_add v).symm
  · exact (Nat.add_zero u).symm

/-- **Rows of a depth-2 MOD_6 circuit are determined by the signature.** -/
theorem row_sig (P : Nat → Bool) (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (hA : ∀ g, g < r → isA g = true → ∀ j, j < n → P j = false → md 6 (a g j) = 0)
    (hB : ∀ g, g < r → isB g = true → ∀ j, j < n → P j = true → md 6 (a g j) = 0)
    (y y' : Nat → Bool)
    (h1 : md 6 (gsum (fun g => cond (isA g) (h g (md 6 (sw (aP P (a g)) y n))) 0) r)
      = md 6 (gsum (fun g => cond (isA g) (h g (md 6 (sw (aP P (a g)) y' n))) 0) r))
    (h2 : ∀ g, g < r → isA g = false → isB g = false →
      md 6 (sw (aP P (a g)) y n) = md 6 (sw (aP P (a g)) y' n))
    (z : Nat → Bool) : C2 n r a h T (mixA P y z) = C2 n r a h T (mixA P y' z) := by
  have key : ∀ w : Nat → Bool, gsum (fun g => h g (md 6 (sw (a g) (mixA P w z) n))) r
      = gsum (fun g => cond (isA g) (h g (md 6 (sw (aP P (a g)) w n))) 0) r
        + gsum (fun g => cond (isA g) 0 (h g (md 6 (sw (a g) (mixA P w z) n)))) r := by
    intro w
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases hAg : isA g
    · rfl
    · show h g (md 6 (sw (a g) (mixA P w z) n)) = h g (md 6 (sw (aP P (a g)) w n))
      rw [sw_mixA, md_add (by decide : 0 < 6), sw_aN_zero P (a g) z n (hA g hg hAg), Nat.add_zero, md_md (by decide : 0 < 6)]
  have rest : gsum (fun g => cond (isA g) 0 (h g (md 6 (sw (a g) (mixA P y z) n)))) r
      = gsum (fun g => cond (isA g) 0 (h g (md 6 (sw (a g) (mixA P y' z) n)))) r := by
    apply gsum_congr
    intro g hg
    cases hAg : isA g
    · show h g (md 6 (sw (a g) (mixA P y z) n)) = h g (md 6 (sw (a g) (mixA P y' z) n))
      rw [sw_mixA, sw_mixA, md_add (by decide : 0 < 6), md_add (by decide : 0 < 6) (sw (aP P (a g)) y' n)]
      cases hBg : isB g
      · rw [h2 g hg hAg hBg]
      · rw [sw_aP_zero P (a g) y n (hB g hg hBg), sw_aP_zero P (a g) y' n (hB g hg hBg)]
    · rfl
  show T (md 6 (gsum (fun g => h g (md 6 (sw (a g) (mixA P y z) n))) r))
    = T (md 6 (gsum (fun g => h g (md 6 (sw (a g) (mixA P y' z) n))) r))
  rw [key y, key y', rest, md_add (by decide : 0 < 6), h1, ← md_add (by decide : 0 < 6)]

end LibAccRowSig

#print axioms LibAccRowSig.mix_term
#print axioms LibAccRowSig.sw_mixA
#print axioms LibAccRowSig.sw_aN_zero
#print axioms LibAccRowSig.sw_aP_zero
#print axioms LibAccRowSig.cond_split
#print axioms LibAccRowSig.row_sig
