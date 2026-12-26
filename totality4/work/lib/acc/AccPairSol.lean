/-
  lib/acc/AccPairSol.lean — T46 shared library, P vs NP cell 5' (round 1080, mixed mod-2/mod-3 solutions by pairs).
  Switching inputs on in pairs (2k, 2k+1) (dbl, dv_even, dv_odd): a form on the doubled point equals the pair-summed
  form on the pair point (pairF, lin_dbl, lin_congr), so Yu's 0/1 solution for the pair-summed F_3 forms gives a
  doubled solution of the original system (pair_sol); and any weight equal on each pair has an even sum on a doubled
  point (sw_dbl, md2_dbl), so the doubled solution keeps every such F_2 form at 0.
    dbl, pairF (definitions); dv_even, dv_odd, add_zero_r, lin_dbl, lin_congr, pair_sol, sw_dbl, md2_dbl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYuSol
import lib.acc.AccMod2Affine
namespace LibAccPairSol
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md dv md_unique)
open LibAccALMSol (linEv)
open LibAccEch2 (Indep)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccYuSol (nthF yu_sol)
open LibAccMod2Affine (sw)

/-- the pair-doubled point: coordinate i reads pair dv 2 i. -/
def dbl (q : Nat → Bool) (i : Nat) : Bool := q (dv 2 i)

theorem dv_even (k : Nat) : dv 2 (2 * k) = k := (md_unique (n := 2) (by decide : 0 < 2) (show 2 * k = 2 * k + 0 from rfl)).2

theorem dv_odd (k : Nat) : dv 2 (2 * k + 1) = k := (md_unique (n := 2) (by decide : 1 < 2) (show 2 * k + 1 = 2 * k + 1 from rfl)).2

/-- pair sums of a form. -/
def pairF {R : Type} (K : CRing R) (c : Nat → R) (k : Nat) : R := K.add (c (2 * k)) (c (2 * k + 1))

theorem add_zero_r {R : Type} (K : CRing R) (a : R) : K.add a K.zero = a := (K.add_comm a K.zero).trans (K.zero_add a)

/-- **A form on the doubled point is the pair-summed form on the pair point.** -/
theorem lin_dbl {R : Type} (K : CRing R) (c : Nat → R) (q : Nat → Bool) :
    ∀ M, linEv K c (dbl q) (2 * M) = linEv K (pairF K c) q M
  | 0 => rfl
  | M + 1 => by
    show K.add (K.add (linEv K c (dbl q) (2 * M)) (cond (q (dv 2 (2 * M))) (c (2 * M)) K.zero))
        (cond (q (dv 2 (2 * M + 1))) (c (2 * M + 1)) K.zero) =
      K.add (linEv K (pairF K c) q M) (cond (q M) (K.add (c (2 * M)) (c (2 * M + 1))) K.zero)
    rw [dv_even, dv_odd, lin_dbl K c q M]
    cases q M
    · show K.add (K.add _ K.zero) K.zero = K.add _ K.zero
      rw [add_zero_r K, add_zero_r K]
    · exact K.add_assoc _ _ _

theorem lin_congr {R : Type} (K : CRing R) (c d : Nat → R) (p : Nat → Bool) (h : ∀ k, c k = d k) :
    ∀ M, linEv K c p M = linEv K d p M
  | 0 => rfl
  | M + 1 => by
    show K.add (linEv K c p M) (cond (p M) (c M) K.zero) = K.add (linEv K d p M) (cond (p M) (d M) K.zero)
    rw [lin_congr K c d p h M, h M]

/-- **Pair solution (F_3 side).** If the pair-summed forms V_j of forms c_j are independent and satisfy Yu's
    condition, every right-hand side has a 0/1 solution that switches inputs on in pairs (2k, 2k+1). -/
theorem pair_sol (M m : Nat) (V : List (Nat → ZN 2)) (c : Nat → Nat → ZN 2)
    (hV : ∀ j k, nthF (znR 2) V j k = pairF (znR 2) (c j) k)
    (hl : V.length = m + 1) (hi : Indep (znR 2) M V) (hm : MS fld3 M (fun i => 4 * i - 2) V) (b : Nat → ZN 2) :
    ∃ q : Nat → Bool, ∀ j, j < m + 1 → linEv (znR 2) (c j) (dbl q) (2 * M) = b j :=
  match yu_sol M m V hl hi hm b with
  | ⟨q, hq⟩ => ⟨q, fun j hj => by
      rw [lin_dbl, ← lin_congr (znR 2) _ _ q (hV j) M]
      exact hq j hj⟩

/-- **Pair solution (F_2 side):** a weight with equal values on each pair has an even sum on any doubled point. -/
theorem sw_dbl (f : Nat → Nat) (hf : ∀ k, f (2 * k) = f (2 * k + 1)) (q : Nat → Bool) :
    ∀ M, sw f (dbl q) (2 * M) = 2 * sw (fun k => f (2 * k)) q M
  | 0 => rfl
  | M + 1 => by
    show sw f (dbl q) (2 * M) + cond (q (dv 2 (2 * M))) (f (2 * M)) 0 + cond (q (dv 2 (2 * M + 1))) (f (2 * M + 1)) 0 =
      2 * (sw (fun k => f (2 * k)) q M + cond (q M) (f (2 * M)) 0)
    rw [dv_even, dv_odd, sw_dbl f hf q M, ← hf M]
    cases q M
    · show 2 * sw (fun k => f (2 * k)) q M + 0 + 0 = 2 * (sw (fun k => f (2 * k)) q M + 0)
      rfl
    · show 2 * sw (fun k => f (2 * k)) q M + f (2 * M) + f (2 * M) = 2 * (sw (fun k => f (2 * k)) q M + f (2 * M))
      lib_nat

theorem md2_dbl (f : Nat → Nat) (hf : ∀ k, f (2 * k) = f (2 * k + 1)) (q : Nat → Bool) (M : Nat) :
    md 2 (sw f (dbl q) (2 * M)) = 0 := by
  rw [sw_dbl f hf q M]
  exact (md_unique (n := 2) (by decide : 0 < 2) (show 2 * sw (fun k => f (2 * k)) q M = 2 * sw (fun k => f (2 * k)) q M + 0 from rfl)).1

end LibAccPairSol

#print axioms LibAccPairSol.dv_even
#print axioms LibAccPairSol.dv_odd
#print axioms LibAccPairSol.add_zero_r
#print axioms LibAccPairSol.lin_dbl
#print axioms LibAccPairSol.lin_congr
#print axioms LibAccPairSol.pair_sol
#print axioms LibAccPairSol.sw_dbl
#print axioms LibAccPairSol.md2_dbl
