/-
  lang/LocRing — LGL Shimura step, piece E2 (the localization R_f is a ring: the operations on fractions are well
  defined). With x / f^n · y / f^m = (x y) / f^(n+m) and x / f^n + y / f^m = (x f^m + y f^n) / f^(n+m), and LocEq the
  equality of fractions of lang/LocEqv:
      x/f^n = x'/f^n', y/f^m = y'/f^m'  ⇒  (x y)/f^(n+m) = (x' y')/f^(n'+m')                       (loc_mul)
      x/f^n = x'/f^n', y/f^m = y'/f^m'  ⇒  (x f^m + y f^n)/f^(n+m) = (x' f^m' + y' f^n')/f^(n'+m')  (loc_add)
  with witness k + l from the identities key_mul, key_add (powers as atoms). So the sections of the structure sheaf
  on D(f) form a ring, as used by the gluing lemmas (lang/ZarGlueN) and Čech vanishing (lang/CechHpN).
    key_mul, key_add, loc_mul, loc_add
  Lean 4 core plus lang/LocEqv; proofs by hand (lib_ring), no axioms.
-/
import lang.LocEqv

namespace LocRing

open DetChain LibRing FrobTrace2 FrobBase LocEqv

section
variable {R : Type} (K : CRing R)

theorem key_mul (fk fl fn fn' fm fm' x x' y y' : R) :
    K.mul (K.mul fk fl) (K.add (K.mul (K.mul x y) (K.mul fn' fm')) (K.neg (K.mul (K.mul x' y') (K.mul fn fm))))
      = K.add (K.mul (K.mul fl (K.mul y fm')) (K.mul fk (K.add (K.mul x fn') (K.neg (K.mul x' fn)))))
          (K.mul (K.mul fk (K.mul x' fn)) (K.mul fl (K.add (K.mul y fm') (K.neg (K.mul y' fm))))) := by
  lib_ring

theorem key_add (fk fl fn fn' fm fm' x x' y y' : R) :
    K.mul (K.mul fk fl) (K.add (K.mul (K.add (K.mul x fm) (K.mul y fn)) (K.mul fn' fm'))
        (K.neg (K.mul (K.add (K.mul x' fm') (K.mul y' fn')) (K.mul fn fm))))
      = K.add (K.mul (K.mul fl (K.mul fm fm')) (K.mul fk (K.add (K.mul x fn') (K.neg (K.mul x' fn)))))
          (K.mul (K.mul fk (K.mul fn fn')) (K.mul fl (K.add (K.mul y fm') (K.neg (K.mul y' fm))))) := by
  lib_ring

/-- **the product of fractions is well defined.** -/
theorem loc_mul (f x x' y y' : R) (n n' m m' : Nat) (h1 : LocEq K f x x' n n') (h2 : LocEq K f y y' m m') :
    LocEq K f (K.mul x y) (K.mul x' y') (n + m) (n' + m') := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨k + l, ?_⟩
  rw [pow_addR K f k l, pow_addR K f n' m', pow_addR K f n m,
    key_mul K (powR K f k) (powR K f l) (powR K f n) (powR K f n') (powR K f m) (powR K f m') x x' y y', hk, hl]
  lib_ring

/-- **the sum of fractions is well defined.** -/
theorem loc_add (f x x' y y' : R) (n n' m m' : Nat) (h1 : LocEq K f x x' n n') (h2 : LocEq K f y y' m m') :
    LocEq K f (K.add (K.mul x (powR K f m)) (K.mul y (powR K f n)))
      (K.add (K.mul x' (powR K f m')) (K.mul y' (powR K f n'))) (n + m) (n' + m') := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨k + l, ?_⟩
  rw [pow_addR K f k l, pow_addR K f n' m', pow_addR K f n m,
    key_add K (powR K f k) (powR K f l) (powR K f n) (powR K f n') (powR K f m) (powR K f m') x x' y y', hk, hl]
  lib_ring

end

end LocRing

#print axioms LocRing.key_mul
#print axioms LocRing.key_add
#print axioms LocRing.loc_mul
#print axioms LocRing.loc_add
