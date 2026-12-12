/-
  lib/Sym3Rec.lean — T46 shared library (G1527, agent1 Sym³): the symmetric-cube recursion for Hecke eigenvectors.

  The Sym³ local factor of (α, β) (α + β = P, αβ = Q) has roots α³, α²β, αβ², β³ and factors as
    (x² − (P³ − 3PQ)x + Q³)(x² − QPx + Q³),
  e₁ = P³ − 2PQ, e₂ = QP⁴ − 3P²Q² + 2Q³, e₃ = Q³(P³ − 2PQ), e₄ = Q⁶.
    rec4_of_rec2   Y(r+2) = S·Y(r+1) − T·Y(r)  ⇒  Y satisfies the 4-term recursion of (x² − Sx + T)(x² − Ax + B)
    decim_rec      X ∈ Rec(P, Q) ⇒ s ↦ X(ks + m) ∈ Rec(V_k, Q^k)
    V_three        V_3 = P³ − 3PQ
    sym3_rec       s ↦ X(3s + m) satisfies Y(s+4) − e₁Y(s+3) + e₂Y(s+2) − e₃Y(s+1) + e₄Y(s) = 0
    hecke_sym3     the same for s ↦ a(p^(3s+m)) of a T_p-eigenvector (eigenvalue λ, factor c): P = λ, Q = c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RecDecim

namespace LibSym3Rec
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R)

theorem rec4_of_rec2 (S T A B : R) (Y : Nat → R) (hY : Rec K S T Y) (r : Nat) :
    K.add (K.add (K.add (K.add (Y (r + 4)) (K.neg (K.mul (K.add S A) (Y (r + 3)))))
      (K.mul (K.add (K.add T (K.mul S A)) B) (Y (r + 2))))
      (K.neg (K.mul (K.add (K.mul S B) (K.mul A T)) (Y (r + 1)))))
      (K.mul (K.mul T B) (Y r)) = K.zero := by
  have y2 : Y (r + 2) = _ := hY r
  have y3 : Y (r + 3) = _ := hY (r + 1)
  have y4 : Y (r + 4) = _ := hY (r + 2)
  rw [y4, y3, y2]
  generalize Y (r + 1) = b1
  generalize Y r = b0
  lib_ring

theorem decim_rec (P Q : R) (X : Nat → R) (hX : Rec K P Q X) (k m : Nat) :
    Rec K (V K P Q k) (pw K Q k) (fun s => X (k * s + m)) := fun s => by
  have d := LibRecDecim.decim K P Q X hX k (k * s + m)
  show X (k * (s + 2) + m) = K.add (K.mul (V K P Q k) (X (k * (s + 1) + m))) (K.neg (K.mul (pw K Q k) (X (k * s + m))))
  rw [show k * (s + 1) + m = k + (k * s + m) by lib_nat, show k * (s + 2) + m = k + k + (k * s + m) by lib_nat, d]
  generalize X (k + k + (k * s + m)) = Z
  generalize X (k * s + m) = W
  lib_ring

theorem V_three (P Q : R) : V K P Q 3 = K.add (K.mul P (K.mul P P)) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul P Q))) := by
  show K.add (K.mul P (K.add (K.mul P P) (K.neg (K.mul Q (K.add K.one K.one))))) (K.neg (K.mul Q P)) = _
  lib_ring

theorem pw_three (Q : R) : pw K Q 3 = K.mul Q (K.mul Q Q) := by
  show K.mul (K.mul (K.mul K.one Q) Q) Q = _; lib_ring

theorem sym3_rec (P Q : R) (X : Nat → R) (hX : Rec K P Q X) (m s : Nat) :
    let Y := fun s => X (3 * s + m)
    K.add (K.add (K.add (K.add (Y (s + 4))
      (K.neg (K.mul (K.add (K.mul P (K.mul P P)) (K.neg (K.mul (K.add K.one K.one) (K.mul P Q)))) (Y (s + 3)))))
      (K.mul (K.add (K.add (K.mul Q (K.mul (K.mul P P) (K.mul P P)))
          (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul P P) (K.mul Q Q)))))
          (K.mul (K.add K.one K.one) (K.mul Q (K.mul Q Q)))) (Y (s + 2))))
      (K.neg (K.mul (K.mul (K.mul Q (K.mul Q Q)) (K.add (K.mul P (K.mul P P)) (K.neg (K.mul (K.add K.one K.one) (K.mul P Q)))))
        (Y (s + 1)))))
      (K.mul (K.mul (K.mul Q (K.mul Q Q)) (K.mul Q (K.mul Q Q))) (Y s)) = K.zero := by
  intro Y
  have h := rec4_of_rec2 K (V K P Q 3) (pw K Q 3) (K.mul Q P) (K.mul Q (K.mul Q Q)) Y (decim_rec K P Q X hX 3 m) s
  rw [V_three, pw_three] at h
  rw [← h]
  generalize Y (s + 4) = y4
  generalize Y (s + 3) = y3
  generalize Y (s + 2) = y2
  generalize Y (s + 1) = y1
  generalize Y s = y0
  lib_ring

theorem hecke_sym3 {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (ha : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (m s : Nat) :
    let Y := fun s => a (LibHeckeEigen.pp p (3 * s + m))
    K.add (K.add (K.add (K.add (Y (s + 4))
      (K.neg (K.mul (K.add (K.mul l (K.mul l l)) (K.neg (K.mul (K.add K.one K.one) (K.mul l c)))) (Y (s + 3)))))
      (K.mul (K.add (K.add (K.mul c (K.mul (K.mul l l) (K.mul l l)))
          (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul l l) (K.mul c c)))))
          (K.mul (K.add K.one K.one) (K.mul c (K.mul c c)))) (Y (s + 2))))
      (K.neg (K.mul (K.mul (K.mul c (K.mul c c)) (K.add (K.mul l (K.mul l l)) (K.neg (K.mul (K.add K.one K.one) (K.mul l c)))))
        (Y (s + 1)))))
      (K.mul (K.mul (K.mul c (K.mul c c)) (K.mul c (K.mul c c))) (Y s)) = K.zero :=
  sym3_rec K l c _ (LibRSRec.eig_rec K hp c l a ha) m s

end LibSym3Rec

#print axioms LibSym3Rec.rec4_of_rec2
#print axioms LibSym3Rec.decim_rec
#print axioms LibSym3Rec.V_three
#print axioms LibSym3Rec.pw_three
#print axioms LibSym3Rec.sym3_rec
#print axioms LibSym3Rec.hecke_sym3
