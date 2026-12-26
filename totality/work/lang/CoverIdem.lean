/-
  lang/CoverIdem — LGL Shimura step, piece E2 (the sheaf condition for the cover by an idempotent, as an explicit
  equalizer). In a commutative ring P with e e = e (for instance the idempotent of lang/EtaleIdem in P/(f)), the two
  pieces P e and P (1 − e) cover Spec P with empty overlap (e (1 − e) = 0, overlap). The sheaf condition holds:
      (a e + b (1 − e)) e = a e,  (a e + b (1 − e)) (1 − e) = b (1 − e)       (glue_l, glue_r: any pair glues)
      x e = 0 and x (1 − e) = 0  ⇒  x = 0                                    (sep: sections are separated)
      x e = y e and x (1 − e) = y (1 − e)  ⇒  x = y                         (unique: the gluing is unique)
  so P = P e × P (1 − e): the structure presheaf is a sheaf for idempotent (Zariski and finite étale) covers.
    overlap, glue_l, glue_r, sep, unique
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace CoverIdem

open DetChain LibRing

section
variable {P : Type} (K : CRing P)

/-- **the pieces do not overlap: e (1 − e) = 0.** -/
theorem overlap (e : P) (he : K.add (K.mul e e) (K.neg e) = K.zero) : K.mul e (K.add K.one (K.neg e)) = K.zero := by
  have h : K.mul e (K.add K.one (K.neg e)) = K.neg (K.add (K.mul e e) (K.neg e)) := by lib_ring
  rw [h, he]
  lib_ring

theorem glue_l (e a b : P) (he : K.add (K.mul e e) (K.neg e) = K.zero) :
    K.mul (K.add (K.mul a e) (K.mul b (K.add K.one (K.neg e)))) e = K.mul a e := by
  have h : K.mul (K.add (K.mul a e) (K.mul b (K.add K.one (K.neg e)))) e
      = K.add (K.mul a e) (K.mul (K.add a (K.neg b)) (K.add (K.mul e e) (K.neg e))) := by lib_ring
  rw [h, he]
  lib_ring

theorem glue_r (e a b : P) (he : K.add (K.mul e e) (K.neg e) = K.zero) :
    K.mul (K.add (K.mul a e) (K.mul b (K.add K.one (K.neg e)))) (K.add K.one (K.neg e))
      = K.mul b (K.add K.one (K.neg e)) := by
  have h : K.mul (K.add (K.mul a e) (K.mul b (K.add K.one (K.neg e)))) (K.add K.one (K.neg e))
      = K.add (K.mul b (K.add K.one (K.neg e))) (K.mul (K.add b (K.neg a)) (K.add (K.mul e e) (K.neg e))) := by lib_ring
  rw [h, he]
  lib_ring

/-- **sections are separated.** -/
theorem sep (e x : P) (h1 : K.mul x e = K.zero) (h2 : K.mul x (K.add K.one (K.neg e)) = K.zero) : x = K.zero := by
  have h : x = K.add (K.mul x e) (K.mul x (K.add K.one (K.neg e))) := by lib_ring
  rw [h, h1, h2]
  lib_ring

/-- **the gluing is unique.** -/
theorem unique (e x y : P) (h1 : K.mul x e = K.mul y e)
    (h2 : K.mul x (K.add K.one (K.neg e)) = K.mul y (K.add K.one (K.neg e))) : x = y := by
  have hx : x = K.add (K.mul x e) (K.mul x (K.add K.one (K.neg e))) := by lib_ring
  have hy : y = K.add (K.mul y e) (K.mul y (K.add K.one (K.neg e))) := by lib_ring
  rw [hx, h1, h2, ← hy]

end

end CoverIdem

#print axioms CoverIdem.overlap
#print axioms CoverIdem.glue_l
#print axioms CoverIdem.glue_r
#print axioms CoverIdem.sep
#print axioms CoverIdem.unique
