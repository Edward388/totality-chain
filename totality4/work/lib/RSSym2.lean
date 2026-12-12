/-
  lib/RSSym2.lean — T46 shared library (G1529, agent1 Sym³·RS): the Rankin–Selberg product f ⊗ Sym² f.

  Roots {α, β} × {α², αβ, β²} = Sym³ roots ∪ {α²β, αβ²}: the local factor is
    F(x) = (x² − Sx + Q³)(x² − QPx + Q³)²,  S = P³ − 3PQ,
  F = x⁶ + f₅x⁵ + … + f₀ with f₅ = −(S + 2QP), f₄ = Q²P² + 3Q³ + 2QPS, f₃ = −(4Q⁴P + S(Q²P² + 2Q³)),
  f₂ = 3Q⁶ + 2Q⁴PS + Q⁵P², f₁ = −(SQ⁶ + 2Q⁷P), f₀ = Q⁹.
    Sym2Rec    Z(r+3) = (P² − Q)Z(r+2) − Q(P² − Q)Z(r+1) + Q³Z(r)      (the Sym² local factor)
    rs_sym2    X ∈ Rec(P, Q), Z ∈ Sym2Rec  ⇒  u = X·Z satisfies Σ f_i u(r+i) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sym4Rec

namespace LibRSSym2
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R)

def Sym2Rec (P Q : R) (Z : Nat → R) : Prop :=
  ∀ r, Z (r + 3) = K.add (K.add (K.mul (K.add (K.mul P P) (K.neg Q)) (Z (r + 2)))
    (K.neg (K.mul (K.mul Q (K.add (K.mul P P) (K.neg Q))) (Z (r + 1))))) (K.mul (K.mul Q (K.mul Q Q)) (Z r))

set_option maxRecDepth 200000 in
theorem rs_sym2 (P Q : R) (X Z : Nat → R) (hX : Rec K P Q X) (hZ : Sym2Rec K P Q Z) (r : Nat) :
    let S := K.add (K.mul P (K.mul P P)) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul P Q)))
    let Q2 := K.mul Q Q
    let Q3 := K.mul Q Q2
    let u := fun i => K.mul (X i) (Z i)
    K.add (K.add (K.add (K.add (K.add (K.add (u (r + 6))
      (K.neg (K.mul (K.add S (K.mul (K.add K.one K.one) (K.mul Q P))) (u (r + 5)))))
      (K.mul (K.add (K.add (K.mul Q2 (K.mul P P)) (K.mul (K.add K.one (K.add K.one K.one)) Q3))
        (K.mul (K.add K.one K.one) (K.mul (K.mul Q P) S))) (u (r + 4))))
      (K.neg (K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul Q Q3) P))
        (K.mul S (K.add (K.mul Q2 (K.mul P P)) (K.mul (K.add K.one K.one) Q3)))) (u (r + 3)))))
      (K.mul (K.add (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.mul Q3 Q3))
        (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul Q Q3) P) S))) (K.mul (K.mul Q2 Q3) (K.mul P P))) (u (r + 2))))
      (K.neg (K.mul (K.add (K.mul S (K.mul Q3 Q3)) (K.mul (K.add K.one K.one) (K.mul (K.mul Q (K.mul Q3 Q3)) P))) (u (r + 1)))))
      (K.mul (K.mul Q3 (K.mul Q3 Q3)) (u r)) = K.zero := by
  dsimp only
  have x2 : X (r + 2) = _ := hX r
  have x3 : X (r + 3) = _ := hX (r + 1)
  have x4 : X (r + 4) = _ := hX (r + 2)
  have x5 : X (r + 5) = _ := hX (r + 3)
  have x6 : X (r + 6) = _ := hX (r + 4)
  have z3 : Z (r + 3) = _ := hZ r
  have z4 : Z (r + 4) = _ := hZ (r + 1)
  have z5 : Z (r + 5) = _ := hZ (r + 2)
  have z6 : Z (r + 6) = _ := hZ (r + 3)
  rw [x6, x5, x4, x3, x2, z6, z5, z4, z3]
  generalize X (r + 1) = a1
  generalize X r = a0
  generalize Z (r + 2) = b2
  generalize Z (r + 1) = b1
  generalize Z r = b0
  lib_ring

end LibRSSym2

#print axioms LibRSSym2.rs_sym2
