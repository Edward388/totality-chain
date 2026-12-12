/-
  lib/Sym4Rec.lean — T46 shared library (G1531a, agent1 Sym^k): the symmetric-fourth-power recursion for Hecke eigenvectors.

  Roots of Sym⁴ of (α, β): α⁴, β⁴ (x² − V₄x + Q⁴), α³β = Qα², αβ³ = Qβ² (x² − Q V₂ x + Q⁴), α²β² = Q² (x − Q²).
    rec_cubic_ext  Y ∈ Rec(S, T) ⇒ Y satisfies the 6-term recursion of (x² − Sx + T)(x³ + g₂x² + g₁x + g₀) for any g
    V_two, V_four  V₂ = P² − 2Q, V₄ = P⁴ − 4P²Q + 2Q²
    sym4_rec       s ↦ X(4s + m) satisfies the Sym⁴ recursion: S = V₄, T = Q⁴,
                   g = (x² − Q V₂ x + Q⁴)(x − Q²): g₂ = −(Q V₂ + Q²), g₁ = Q⁴ + Q³V₂, g₀ = −Q⁶
    hecke_sym4     the same for s ↦ a(p^(4s+m)) of a T_p-eigenvector (P = λ, Q = c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sym3Rec

namespace LibSym4Rec
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R)

theorem rec_cubic_ext (S T g2 g1 g0 : R) (Y : Nat → R) (hY : Rec K S T Y) (r : Nat) :
    K.add (K.add (K.add (K.add (K.add (Y (r + 5)) (K.mul (K.add g2 (K.neg S)) (Y (r + 4))))
      (K.mul (K.add (K.add g1 (K.neg (K.mul S g2))) T) (Y (r + 3))))
      (K.mul (K.add (K.add g0 (K.neg (K.mul S g1))) (K.mul T g2)) (Y (r + 2))))
      (K.mul (K.add (K.mul T g1) (K.neg (K.mul S g0))) (Y (r + 1))))
      (K.mul (K.mul T g0) (Y r)) = K.zero := by
  have y2 : Y (r + 2) = _ := hY r
  have y3 : Y (r + 3) = _ := hY (r + 1)
  have y4 : Y (r + 4) = _ := hY (r + 2)
  have y5 : Y (r + 5) = _ := hY (r + 3)
  rw [y5, y4, y3, y2]
  generalize Y (r + 1) = b1
  generalize Y r = b0
  lib_ring

theorem V_two (P Q : R) : V K P Q 2 = K.add (K.mul P P) (K.neg (K.mul (K.add K.one K.one) Q)) := by
  show K.add (K.mul P P) (K.neg (K.mul Q (K.add K.one K.one))) = _; lib_ring

theorem V_four (P Q : R) : V K P Q 4 = K.add (K.add (K.mul (K.mul P P) (K.mul P P))
    (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul P P) Q))))
    (K.mul (K.add K.one K.one) (K.mul Q Q)) := by
  show K.add (K.mul P (V K P Q 3)) (K.neg (K.mul Q (V K P Q 2))) = _
  rw [LibSym3Rec.V_three, V_two]; lib_ring

theorem sym4_rec (P Q : R) (X : Nat → R) (hX : Rec K P Q X) (m s : Nat) :
    let Y := fun s => X (4 * s + m)
    let S := V K P Q 4
    let T := pw K Q 4
    let g2 := K.neg (K.add (K.mul Q (V K P Q 2)) (K.mul Q Q))
    let g1 := K.add (pw K Q 4) (K.mul (K.mul Q (K.mul Q Q)) (V K P Q 2))
    let g0 := K.neg (K.mul (pw K Q 4) (K.mul Q Q))
    K.add (K.add (K.add (K.add (K.add (Y (s + 5)) (K.mul (K.add g2 (K.neg S)) (Y (s + 4))))
      (K.mul (K.add (K.add g1 (K.neg (K.mul S g2))) T) (Y (s + 3))))
      (K.mul (K.add (K.add g0 (K.neg (K.mul S g1))) (K.mul T g2)) (Y (s + 2))))
      (K.mul (K.add (K.mul T g1) (K.neg (K.mul S g0))) (Y (s + 1))))
      (K.mul (K.mul T g0) (Y s)) = K.zero :=
  rec_cubic_ext K _ _ _ _ _ _ (LibSym3Rec.decim_rec K P Q X hX 4 m) s

theorem hecke_sym4 {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (ha : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (m s : Nat) :
    let Y := fun s => a (LibHeckeEigen.pp p (4 * s + m))
    let S := V K l c 4
    let T := pw K c 4
    let g2 := K.neg (K.add (K.mul c (V K l c 2)) (K.mul c c))
    let g1 := K.add (pw K c 4) (K.mul (K.mul c (K.mul c c)) (V K l c 2))
    let g0 := K.neg (K.mul (pw K c 4) (K.mul c c))
    K.add (K.add (K.add (K.add (K.add (Y (s + 5)) (K.mul (K.add g2 (K.neg S)) (Y (s + 4))))
      (K.mul (K.add (K.add g1 (K.neg (K.mul S g2))) T) (Y (s + 3))))
      (K.mul (K.add (K.add g0 (K.neg (K.mul S g1))) (K.mul T g2)) (Y (s + 2))))
      (K.mul (K.add (K.mul T g1) (K.neg (K.mul S g0))) (Y (s + 1))))
      (K.mul (K.mul T g0) (Y s)) = K.zero :=
  sym4_rec K l c _ (LibRSRec.eig_rec K hp c l a ha) m s

end LibSym4Rec

#print axioms LibSym4Rec.rec_cubic_ext
#print axioms LibSym4Rec.V_two
#print axioms LibSym4Rec.V_four
#print axioms LibSym4Rec.sym4_rec
#print axioms LibSym4Rec.hecke_sym4
