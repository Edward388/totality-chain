/-
  lib/Sym3Coef.lean — T46 shared library (G1528, agent1 Sym³): the coefficients of the symmetric-cube local factor.

  For (P, Q) = (α + β, αβ): e₁ … e₄ as in Sym3Rec, and
    b3 r       = h_r(α³, α²β, αβ², β³): b3 0 = 1, b3 1 = e₁, b3 2 = e₁² − e₂, b3 3 = e₁ b3 2 − e₂ e₁ + e₃,
                 b3 (r+4) = e₁ b3 (r+3) − e₂ b3 (r+2) + e₃ b3 (r+1) − e₄ b3 r     (Σ b3 r X^r = 1 / Π (1 − root·X))
    b3_one     b3 1 = U_4 = P³ − 2PQ
    b3_two     b3 2 = U_7 + Q²·U_3                        (Sym² Sym³ = Sym⁶ ⊕ Sym² ⊗ det²)
    hecke_b3_one, hecke_b3_two   for a normalized T_p-eigenvector: b(p) = a(p³), b(p²) = a(p⁶) + c²·a(p²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sym3Rec

namespace LibSym3Coef
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R) (P Q : R)

def two : R := K.add K.one K.one
def three : R := K.add K.one (K.add K.one K.one)

def e1 : R := K.add (K.mul P (K.mul P P)) (K.neg (K.mul (two K) (K.mul P Q)))
def e2 : R := K.add (K.add (K.mul Q (K.mul (K.mul P P) (K.mul P P))) (K.neg (K.mul (three K) (K.mul (K.mul P P) (K.mul Q Q)))))
  (K.mul (two K) (K.mul Q (K.mul Q Q)))
def e3 : R := K.mul (K.mul Q (K.mul Q Q)) (e1 K P Q)
def e4 : R := K.mul (K.mul Q (K.mul Q Q)) (K.mul Q (K.mul Q Q))

def b3 : Nat → R
  | 0 => K.one
  | 1 => e1 K P Q
  | 2 => K.add (K.mul (e1 K P Q) (e1 K P Q)) (K.neg (e2 K P Q))
  | 3 => K.add (K.add (K.mul (e1 K P Q) (K.add (K.mul (e1 K P Q) (e1 K P Q)) (K.neg (e2 K P Q))))
      (K.neg (K.mul (e2 K P Q) (e1 K P Q)))) (e3 K P Q)
  | n + 4 => K.add (K.add (K.add (K.mul (e1 K P Q) (b3 (n + 3))) (K.neg (K.mul (e2 K P Q) (b3 (n + 2)))))
      (K.mul (e3 K P Q) (b3 (n + 1)))) (K.neg (K.mul (e4 K Q) (b3 n)))

theorem b3_rec (n : Nat) : b3 K P Q (n + 4) = K.add (K.add (K.add (K.mul (e1 K P Q) (b3 K P Q (n + 3)))
    (K.neg (K.mul (e2 K P Q) (b3 K P Q (n + 2))))) (K.mul (e3 K P Q) (b3 K P Q (n + 1)))) (K.neg (K.mul (e4 K Q) (b3 K P Q n))) := rfl

theorem U3 : U K P Q 3 = K.add (K.mul P P) (K.neg Q) := by
  show K.add (K.mul P (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero)))) (K.neg (K.mul Q K.one)) = _; lib_ring

theorem U4 : U K P Q 4 = e1 K P Q := by
  show K.add (K.mul P (U K P Q 3)) (K.neg (K.mul Q (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero))))) = _
  rw [U3]; unfold e1 two; lib_ring

theorem b3_one : b3 K P Q 1 = U K P Q 4 := (U4 K P Q).symm

theorem b3_two : b3 K P Q 2 = K.add (U K P Q 7) (K.mul (K.mul Q Q) (U K P Q 3)) := by
  have u5 : U K P Q 5 = K.add (K.mul P (U K P Q 4)) (K.neg (K.mul Q (U K P Q 3))) := rfl
  have u6 : U K P Q 6 = K.add (K.mul P (U K P Q 5)) (K.neg (K.mul Q (U K P Q 4))) := rfl
  have u7 : U K P Q 7 = K.add (K.mul P (U K P Q 6)) (K.neg (K.mul Q (U K P Q 5))) := rfl
  rw [u7, u6, u5, U4, U3]
  show K.add (K.mul (e1 K P Q) (e1 K P Q)) (K.neg (e2 K P Q)) = _
  unfold e1 e2 two three; lib_ring

theorem hecke_b3_one {p : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (h1 : a 1 = K.one) :
    b3 K l c 1 = a (LibHeckeEigen.pp p 3) := by
  rw [LibRecDecim.norm_U K hp1 c l a heig h1 3]; exact b3_one K l c

theorem hecke_b3_two {p : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (h1 : a 1 = K.one) :
    b3 K l c 2 = K.add (a (LibHeckeEigen.pp p 6)) (K.mul (K.mul c c) (a (LibHeckeEigen.pp p 2))) := by
  rw [LibRecDecim.norm_U K hp1 c l a heig h1 6, LibRecDecim.norm_U K hp1 c l a heig h1 2]
  exact b3_two K l c

end LibSym3Coef

#print axioms LibSym3Coef.b3_rec
#print axioms LibSym3Coef.U4
#print axioms LibSym3Coef.b3_one
#print axioms LibSym3Coef.b3_two
#print axioms LibSym3Coef.hecke_b3_one
#print axioms LibSym3Coef.hecke_b3_two

#print axioms LibSym3Coef.U3
