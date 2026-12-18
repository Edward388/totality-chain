/-
  lib/SU2PathSym.lean — T46 shared library: first-step decomposition and reversal symmetry of half-line walks
  (lib/SU2PathCK.Pw), and the multiplicities as walks ending at 0.
    beq_symm, dl_symm   [i = c] = [c = i]
    fs0          Pw(1, i, c) = gs_j [j = c] (i)
    gs_comm      gs in the end point commutes with gs in the start point
    first_step   Pw(b + 1, i, c) = Pw(b, i − 1, c) + Pw(b, i + 1, c)   (as gs in the start point)
    Pw_symm      Pw(b, i, c) = Pw(b, c, i)
    Pw_to0       Pw(b, c, 0) = Bf(b, c)
    Bf_split'    a ≤ R  ->  Bf(a + b, c) = Σ_(n≤R) Bf(a, n) Pw(b, c, n)
    sym_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2PathCK

namespace LibSU2PathSym
open LibSatoTateExp (Bf)
open LibSU2WalkImages LibSU2BfConv LibSU2PathCK

theorem beq_symm : ∀ i c, Nat.beq i c = Nat.beq c i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, c + 1 => beq_symm i c

theorem dl_symm (i c : Nat) : dl i c = dl c i := by
  show (bif Nat.beq i c then 1 else 0) = (bif Nat.beq c i then 1 else 0)
  rw [beq_symm]

/-- **Pw(1, i, c) = gs_j [j = c] (i).** -/
theorem fs0 : ∀ i c, Pw 1 i c = gs (fun j => dl j c) i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, c + 1 => by
    show dl (i + 1) c + dl (i + 1) (c + 2) = dl i (c + 1) + dl (i + 2) (c + 1)
    show dl (i + 1) c + dl i (c + 1) = dl i (c + 1) + dl (i + 1) c
    exact Nat.add_comm _ _

/-- **The neighbour sums in the two end points commute.** -/
theorem gs_comm (F : Nat → Nat → Nat) : ∀ i c, gs (fun c' => gs (fun j => F j c') i) c = gs (fun j => gs (F j) c) i
  | 0, 0 => rfl
  | 0, c + 1 => rfl
  | i + 1, 0 => rfl
  | i + 1, c + 1 => by
    show F i c + F (i + 2) c + (F i (c + 2) + F (i + 2) (c + 2)) = F i c + F i (c + 2) + (F (i + 2) c + F (i + 2) (c + 2))
    generalize F i c = a; generalize F (i + 2) c = b; generalize F i (c + 2) = x; generalize F (i + 2) (c + 2) = y
    lib_nat

/-- **First-step decomposition: Pw(b + 1, i, c) = gs_j Pw(b, j, c) (i).** -/
theorem first_step : ∀ b i c, Pw (b + 1) i c = gs (fun j => Pw b j c) i
  | 0, i, c => fs0 i c
  | b + 1, i, c => by
    show gs (Pw (b + 1) i) c = gs (fun j => gs (Pw b j) c) i
    rw [gs_congr (Pw (b + 1) i) (fun c' => gs (fun j => Pw b j c') i) (fun c' => first_step b i c') c, gs_comm]

/-- **Reversal: Pw(b, i, c) = Pw(b, c, i).** -/
theorem Pw_symm : ∀ b i c, Pw b i c = Pw b c i
  | 0, i, c => dl_symm i c
  | b + 1, i, c => by
    show gs (Pw b i) c = Pw (b + 1) c i
    rw [first_step b c i]
    exact gs_congr _ _ (fun x => Pw_symm b i x) c

/-- **Pw(b, c, 0) = Bf(b, c).** -/
theorem Pw_to0 (b c : Nat) : Pw b c 0 = Bf b c := by rw [Pw_symm, Pw_Bf]

/-- **Bf(a + b, c) = Σ_(n≤R) Bf(a, n) Pw(b, c, n) for a ≤ R.** -/
theorem Bf_split' (a b c R : Nat) (hR : a ≤ R) : Bf (a + b) c = sN (fun n => Bf a n * Pw b c n) (R + 1) := by
  rw [Bf_split a b c R hR]
  exact sN_congr _ _ (fun n => by rw [Pw_symm b n c]) (R + 1)

/-- **Spot checks.** -/
theorem sym_check : Pw 5 1 4 = Pw 5 4 1 ∧ Pw 6 3 0 = Bf 6 3 ∧ Pw 4 2 2 = 6 := by decide

end LibSU2PathSym

#print axioms LibSU2PathSym.beq_symm
#print axioms LibSU2PathSym.dl_symm
#print axioms LibSU2PathSym.fs0
#print axioms LibSU2PathSym.gs_comm
#print axioms LibSU2PathSym.first_step
#print axioms LibSU2PathSym.Pw_symm
#print axioms LibSU2PathSym.Pw_to0
#print axioms LibSU2PathSym.Bf_split'
#print axioms LibSU2PathSym.sym_check
