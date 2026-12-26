/-
  lang/ZarGlue — LGL Shimura step, piece E2 (gluing for a Zariski cover by two basic opens). Let F = f^n, G = g^m
  with A F + B G = 1 (the cover D(f) ∪ D(g) = Spec R). Sections x / F on D(f) and y / G on D(g) agree on
  D(f g) when G x = F y. Then z = A x + B y is a global section restricting to both:
      F z = x  and  G z = y                                    (glue_F, glue_G)
  and by lang/ZarSep it is the unique such z (glue_unique). Together with ZarSep this is the sheaf condition for the
  structure presheaf on the cover {D(f), D(g)} (agreement on the overlap taken exactly, without a power of f g).
    glue_F, glue_G, glue_unique
  Lean 4 core plus lang/ZarSep; proofs by hand (lib_ring), no axioms.
-/
import lang.ZarSep

namespace ZarGlue

open DetChain LibRing FrobTrace2 ZarSep

section
variable {R : Type} (K : CRing R)

/-- **F (A x + B y) = x.** -/
theorem glue_F (F G A B x y : R) (h1 : K.add (K.mul A F) (K.mul B G) = K.one) (hxy : K.mul G x = K.mul F y) :
    K.mul F (K.add (K.mul A x) (K.mul B y)) = x := by
  have e : K.mul F (K.add (K.mul A x) (K.mul B y)) = K.add (K.mul (K.mul A F) x) (K.mul B (K.mul F y)) := by lib_ring
  rw [e, ← hxy]
  have e2 : K.add (K.mul (K.mul A F) x) (K.mul B (K.mul G x)) = K.mul (K.add (K.mul A F) (K.mul B G)) x := by lib_ring
  rw [e2, h1]
  lib_ring

/-- **G (A x + B y) = y.** -/
theorem glue_G (F G A B x y : R) (h1 : K.add (K.mul A F) (K.mul B G) = K.one) (hxy : K.mul G x = K.mul F y) :
    K.mul G (K.add (K.mul A x) (K.mul B y)) = y := by
  have e : K.mul G (K.add (K.mul A x) (K.mul B y)) = K.add (K.mul A (K.mul G x)) (K.mul (K.mul B G) y) := by lib_ring
  rw [e, hxy]
  have e2 : K.add (K.mul A (K.mul F y)) (K.mul (K.mul B G) y) = K.mul (K.add (K.mul A F) (K.mul B G)) y := by lib_ring
  rw [e2, h1]
  lib_ring

/-- **the glued section is unique: any z with F z = x and G z = y equals A x + B y.** -/
theorem glue_unique (F G A B x y z : R) (h1 : K.add (K.mul A F) (K.mul B G) = K.one) (hxy : K.mul G x = K.mul F y)
    (hz1 : K.mul F z = x) (hz2 : K.mul G z = y) : z = K.add (K.mul A x) (K.mul B y) := by
  have hF : K.mul (powR K F 1) (K.add z (K.neg (K.add (K.mul A x) (K.mul B y)))) = K.zero := by
    show K.mul (K.mul F K.one) (K.add z (K.neg (K.add (K.mul A x) (K.mul B y)))) = K.zero
    have e : K.mul (K.mul F K.one) (K.add z (K.neg (K.add (K.mul A x) (K.mul B y))))
        = K.add (K.mul F z) (K.neg (K.mul F (K.add (K.mul A x) (K.mul B y)))) := by lib_ring
    rw [e, hz1, glue_F K F G A B x y h1 hxy]
    lib_ring
  have hG : K.mul (powR K G 1) (K.add z (K.neg (K.add (K.mul A x) (K.mul B y)))) = K.zero := by
    show K.mul (K.mul G K.one) (K.add z (K.neg (K.add (K.mul A x) (K.mul B y)))) = K.zero
    have e : K.mul (K.mul G K.one) (K.add z (K.neg (K.add (K.mul A x) (K.mul B y))))
        = K.add (K.mul G z) (K.neg (K.mul G (K.add (K.mul A x) (K.mul B y)))) := by lib_ring
    rw [e, hz2, glue_G K F G A B x y h1 hxy]
    lib_ring
  exact zar_unique K F G A B h1 1 1 z _ hF hG

end

end ZarGlue

#print axioms ZarGlue.glue_F
#print axioms ZarGlue.glue_G
#print axioms ZarGlue.glue_unique
