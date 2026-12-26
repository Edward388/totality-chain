/-
  lang/WeierC4 — LGL Shimura step, piece E10 (the invariant c_4 under changes of coordinates). For
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6, c_4 = (4 a_2)^2 − 24 (2 a_4) = 16 (a_2^2 − 3 a_4) (c4G). Then
      x ↦ x + r  (a_2' = a_2 + 3 r, a_4' = a_4 + 2 a_2 r + 3 r^2):   c_4' = c_4                    (c4_trans)
      x ↦ u^2 x  (a_2' = u^2 a_2, a_4' = u^4 a_4):                   c_4' = u^4 c_4                (c4_scale)
  so c_4 is a modular form of weight 4 on the moduli of Weierstrass curves (the discriminant, of weight 12, is the
  next piece).
    two, three, c4G, trA2, trA4, c4_trans, c4_scale
  Lean 4 core plus lang/FrobTrace2 (for lib_ring); proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace WeierC4

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

def two : R := K.add K.one K.one
def three : R := K.add (two K) K.one

/-- c_4 = 16 (a_2^2 − 3 a_4). -/
def c4G (a2 a4 : R) : R :=
  K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (K.add (K.mul a2 a2) (K.neg (K.mul (three K) a4)))

def trA2 (r a2 : R) : R := K.add a2 (K.mul (three K) r)
def trA4 (r a2 a4 : R) : R := K.add (K.add a4 (K.mul (K.mul (two K) a2) r)) (K.mul (three K) (K.mul r r))

/-- **c_4 is invariant under x ↦ x + r.** -/
theorem c4_trans (r a2 a4 : R) : c4G K (trA2 K r a2) (trA4 K r a2 a4) = c4G K a2 a4 := by
  show K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
      (K.add (K.mul (K.add a2 (K.mul (K.add (K.add K.one K.one) K.one) r)) (K.add a2 (K.mul (K.add (K.add K.one K.one) K.one) r)))
        (K.neg (K.mul (K.add (K.add K.one K.one) K.one)
          (K.add (K.add a4 (K.mul (K.mul (K.add K.one K.one) a2) r)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul r r))))))
    = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
      (K.add (K.mul a2 a2) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) a4)))
  lib_ring

/-- **c_4 has weight 4 under x ↦ u^2 x.** -/
theorem c4_scale (u a2 a4 : R) :
    c4G K (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4)
      = K.mul (K.mul (K.mul u u) (K.mul u u)) (c4G K a2 a4) := by
  show K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
      (K.add (K.mul (K.mul (K.mul u u) a2) (K.mul (K.mul u u) a2))
        (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4))))
    = K.mul (K.mul (K.mul u u) (K.mul u u))
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.add (K.mul a2 a2) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) a4))))
  lib_ring

end

end WeierC4

#print axioms WeierC4.two
#print axioms WeierC4.three
#print axioms WeierC4.c4G
#print axioms WeierC4.trA2
#print axioms WeierC4.trA4
#print axioms WeierC4.c4_trans
#print axioms WeierC4.c4_scale
