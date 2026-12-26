/-
  lib/acc/AccSepLH.lean — T46 shared library, P vs NP cell 5' (round 1347, wall W67 route J2).
  AccSepL.sepL with the OR-type target hypothesis replaced by exactly what its proof uses: a 0/1 point x at which all
  separated-gate forms and the top form vanish (AccSepL.Z) and at which the target differs from its value at 0^n.
  sepL_hard: under NGood and cnt0 <= n, no such x can exist for a function the circuit computes. For OR this point is
  supplied by AccDavLin.dav_lin (any nonzero common zero); for the second count bit b2 it has to be a common zero whose
  number of ones is 2 or 3 mod 4 (statement W65zs), which is the only missing piece for a fixed-depth b2 bound.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSepL
namespace LibAccSepLH
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccSep3 (lay_aff sw_false md6_zero)
open LibAccLayAff (SLay lays cnt0 cst Good up_aff base_aff)
open LibAccSepL (FB FG NGood Z good_of)

/-- **Separation with a hard point.** A layered MOD_6 circuit (layers L, NGood, cnt0 <= n, MOD_6 top with output map
    T) computing f has no 0/1 point x where all forms FG vanish and f x differs from f at 0^n. -/
theorem sepL_hard (n r : Nat) (L : List SLay) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (h0 : cnt0 r L ≤ n)
    (hN : NGood n r L (fun _ => 0) LibAccDep2OrW.eb)
    (hx : ∃ x, Z n x (FB r L) (FG r L (fun _ => 0) LibAccDep2OrW.eb) ∧ f x ≠ f (fun _ => false))
    (hc : ∀ x, T (md 6 (gsum (LibAccDepGen.up (lays L) (fun t => cond (x t) 1 0)) r)) = f x) : False := by
  obtain ⟨x, hz, hne⟩ := hx
  have hz0 : Z n (fun _ => false) (FB r L) (FG r L (fun _ => 0) LibAccDep2OrW.eb) := by
    intro k _; rw [sw_false]; exact md6_zero
  have g1 := good_of n r x L _ _ hN hz
  have g0 := good_of n r (fun _ => false) L _ _ hN hz0
  have top : ∀ a : Nat → Bool, Good n r a L (fun _ => 0) LibAccDep2OrW.eb →
      md 6 (sw (fun j => gsum (fun t => 1 * (cst L (fun _ => 0) LibAccDep2OrW.eb).2 t j) r) a n) = 0 →
      md 6 (gsum (LibAccDepGen.up (lays L) (fun t => cond (a t) 1 0)) r) =
        md 6 (gsum (fun t => 1 * (cst L (fun _ => 0) LibAccDep2OrW.eb).1 t) r) := by
    intro a hG hT
    have hu := up_aff n r a L (fun t => cond (a t) 1 0) (fun _ => 0) LibAccDep2OrW.eb
      (fun t ht => base_aff n a t (Nat.lt_of_lt_of_le ht h0)) hG
    have e : gsum (LibAccDepGen.up (lays L) (fun t => cond (a t) 1 0)) r =
        gsum (fun t => 1 * LibAccDepGen.up (lays L) (fun t => cond (a t) 1 0) t) r :=
      gsum_congr _ _ r (fun i _ => (Nat.one_mul _).symm)
    rw [e, lay_aff n a (fun _ => 1) _ _ _ r hu, ← md_add_r (by decide : 0 < 6), hT, Nat.add_zero]
  have t1 := top x g1.1 g1.2
  have t0 := top (fun _ => false) g0.1 g0.2
  have h1 := hc x
  have h2 := hc (fun _ => false)
  rw [t1] at h1
  rw [t0] at h2
  exact hne (h1.symm.trans h2)

end LibAccSepLH

#print axioms LibAccSepLH.sepL_hard
