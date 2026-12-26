/-
  lib/acc/AccMix2.lean — T46 shared library, P vs NP cell 5' (round 986, W66mix). **The mod-3 half of a MOD_6 top.**
  top_m3 / top_m3': if the number of gates that are on has constant parity b on the subcube ext n', a top
  phi(count mod 6) equals phi(v6 b (count mod 3)) there, so the circuit is a function of the gate count mod 3
  (with AccMix3.top_xor this covers both halves). split23: two counts that differ mod 6 differ mod 2 or mod 3
  (the Y2 / Y3 split of window 5's W53mix). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMix3
namespace LibAccMix2
set_option autoImplicit false
open LibMod (md)
open LibAccSubXorTop (xsF)
open LibAccW66Sub (ext)
open LibAccMix3 (gc par_gc v6 md6_split)

/-- **A MOD_6 top whose gate count has constant parity on the subcube reads only the count mod 3 there.** -/
theorem top_m3 (F : Nat → (Nat → Bool) → Bool) (r n' : Nat) (b : Bool) (φ : Nat → Bool) (T : (Nat → Bool) → Bool)
    (hC : ∀ y, φ (md 6 (gc F r (ext n' y))) = T y) (h2 : ∀ y, xsF F r (ext n' y) = b) :
    ∀ y, φ (md 6 (v6 b (md 3 (gc F r (ext n' y))))) = T y := by
  intro y
  rw [← hC y, md6_split (gc F r (ext n' y)) (md 3 (gc F r (ext n' y))) b (by rw [par_gc, h2 y])
    (LibMod.md_md (by decide) _).symm]

/-- The same with the parity read from the count itself. -/
theorem top_m3' (F : Nat → (Nat → Bool) → Bool) (r n' : Nat) (b : Bool) (φ : Nat → Bool) (T : (Nat → Bool) → Bool)
    (hC : ∀ y, φ (md 6 (gc F r (ext n' y))) = T y) (h2 : ∀ y, md 2 (gc F r (ext n' y)) = cond b 1 0) :
    ∀ y, φ (md 6 (v6 b (md 3 (gc F r (ext n' y))))) = T y := by
  intro y
  rw [← hC y, md6_split (gc F r (ext n' y)) (md 3 (gc F r (ext n' y))) b (h2 y) (LibMod.md_md (by decide) _).symm]

/-- Exactly one of the two halves of a MOD_6 test changes on y: if y and 1 differ mod 6, they differ mod 2 or
    mod 3 (the split of 5's Y2 / Y3). -/
theorem split23 (s t : Nat) (h : md 6 s ≠ md 6 t) : md 2 s ≠ md 2 t ∨ md 3 s ≠ md 3 t := by
  cases h2 : Nat.beq (md 2 s) (md 2 t)
  · exact .inl (fun e => by rw [e, LibMod.beq_self] at h2; exact Bool.noConfusion h2)
  · cases h3 : Nat.beq (md 3 s) (md 3 t)
    · exact .inr (fun e => by rw [e, LibMod.beq_self] at h3; exact Bool.noConfusion h3)
    · have e := LibAccCrt6.crt6 s t
      rw [h2, h3] at e
      exact absurd (Nat.eq_of_beq_eq_true e) h

end LibAccMix2

#print axioms LibAccMix2.top_m3
#print axioms LibAccMix2.top_m3'
#print axioms LibAccMix2.split23
