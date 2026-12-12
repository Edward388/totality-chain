/-
  lib/SymKRec.lean — T46 shared library (G1531c, agent1 Sym^k): the Sym^k recursion for every k.

  Roots of Sym^k of (α, β) (α + β = P, αβ = Q): α^(k−j)β^j = Q^j·α^(k−2j) and its mirror, so the Sym^k local factor is
    Π_{0 ≤ j < k/2} (x² − Q^j V_(k−2j) x + Q^k)  ·  (x − Q^(k/2) if k is even),      V = Lucas V-sequence.
    symQ k J        coefficients of Π_{j ≤ J} (x² − Q^j V_(k−2j) x + Q^k)      (degree 2J + 2)
    symQ_rec        s ↦ X(ks + m) satisfies RecP (2J+2) (symQ k J)            (any J; RecDecim + RecPoly)
    sym_odd         k = 2J + 1: the full Sym^k recursion (degree k + 1)
    sym_even        k = 2J + 2: the full Sym^k recursion, with the extra factor (x − Q^(J+1))
    hecke_sym_odd, hecke_sym_even   the same for s ↦ a(p^(ks+m)) of a T_p-eigenvector (P = λ, Q = c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RecPoly

namespace LibSymKRec
open DetChain LibRing LibLucasSeq LibRecPoly

variable {R : Type} (K : CRing R) (P Q : R)

def symQ (k : Nat) : Nat → Nat → R
  | 0 => quadC K (V K P Q k) (pw K Q k)
  | J + 1 => mulQuad K (K.mul (pw K Q (J + 1)) (V K P Q (k - 2 * (J + 1)))) (pw K Q k) (2 * J + 2) (symQ k J)

theorem symQ_rec (X : Nat → R) (hX : Rec K P Q X) (k m : Nat) :
    ∀ J, RecP K (2 * J + 2) (symQ K P Q k J) (fun s => X (k * s + m))
  | 0 => recP_of_rec K _ _ _ (LibSym3Rec.decim_rec K P Q X hX k m)
  | J + 1 => by
    have h := recP_mulQuad K (K.mul (pw K Q (J + 1)) (V K P Q (k - 2 * (J + 1)))) (pw K Q k) (2 * J + 2)
      (symQ K P Q k J) _ (symQ_rec X hX k m J)
    rw [show 2 * J + 2 + 2 = 2 * (J + 1) + 2 by lib_nat] at h
    exact h

theorem sym_odd (X : Nat → R) (hX : Rec K P Q X) (J m : Nat) :
    RecP K (2 * J + 2) (symQ K P Q (2 * J + 1) J) (fun s => X ((2 * J + 1) * s + m)) :=
  symQ_rec K P Q X hX (2 * J + 1) m J

theorem sym_even (X : Nat → R) (hX : Rec K P Q X) (J m : Nat) :
    RecP K (2 * J + 3) (mulLin K (pw K Q (J + 1)) (2 * J + 2) (symQ K P Q (2 * J + 2) J)) (fun s => X ((2 * J + 2) * s + m)) :=
  recP_mulLin K _ _ _ _ (symQ_rec K P Q X hX (2 * J + 2) m J)

theorem hecke_sym_odd {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (ha : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (J m : Nat) :
    RecP K (2 * J + 2) (symQ K l c (2 * J + 1) J) (fun s => a (LibHeckeEigen.pp p ((2 * J + 1) * s + m))) :=
  sym_odd K l c _ (LibRSRec.eig_rec K hp c l a ha) J m

theorem hecke_sym_even {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (ha : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (J m : Nat) :
    RecP K (2 * J + 3) (mulLin K (pw K c (J + 1)) (2 * J + 2) (symQ K l c (2 * J + 2) J))
      (fun s => a (LibHeckeEigen.pp p ((2 * J + 2) * s + m))) :=
  sym_even K l c _ (LibRSRec.eig_rec K hp c l a ha) J m

end LibSymKRec

#print axioms LibSymKRec.symQ_rec
#print axioms LibSymKRec.sym_odd
#print axioms LibSymKRec.sym_even
#print axioms LibSymKRec.hecke_sym_odd
#print axioms LibSymKRec.hecke_sym_even
