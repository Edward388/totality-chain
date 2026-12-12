/-
  lib/RSRec.lean — T46 shared library (G1493–G1494, agent1 Sym³·RS): Rankin–Selberg and symmetric-square recursions.

  For X with X(n+2) = P·X(n+1) − Q·X(n) and Y with Y(n+2) = P'·Y(n+1) − Q'·Y(n) (LibLucasSeq.Rec):
    rs_rec     u = X·Y satisfies the degree-4 recursion of the Rankin–Selberg local factor
                 u(r+4) − e₁u(r+3) + e₂u(r+2) − e₃u(r+1) + e₄u(r) = 0,
                 e₁ = PP', e₂ = P²Q' + P'²Q − 2QQ', e₃ = QQ'PP', e₄ = Q²Q'²     (all r)
    sym2_rec   X(m+6) − (P² − Q)X(m+4) + (QP² − Q²)X(m+2) − Q³X(m) = 0   (all m; symmetric square)
    hecke_rs, hecke_sym2   the same for a(p^r)b(p^r) and a(p^(2r)) of T_p-eigenvectors (HeckeEigen.eig_pow)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LucasSeq
import lib.HeckeEigen

namespace LibRSRec
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R)

theorem rs_rec (P Q P' Q' : R) (X Y : Nat → R) (hX : Rec K P Q X) (hY : Rec K P' Q' Y) (r : Nat) :
    K.add (K.add (K.add (K.add (K.mul (X (r + 4)) (Y (r + 4)))
      (K.neg (K.mul (K.mul P P') (K.mul (X (r + 3)) (Y (r + 3))))))
      (K.mul (K.add (K.add (K.mul (K.mul P P) Q') (K.mul (K.mul P' P') Q)) (K.neg (K.mul (K.add K.one K.one) (K.mul Q Q'))))
        (K.mul (X (r + 2)) (Y (r + 2)))))
      (K.neg (K.mul (K.mul (K.mul Q Q') (K.mul P P')) (K.mul (X (r + 1)) (Y (r + 1))))))
      (K.mul (K.mul (K.mul Q Q) (K.mul Q' Q')) (K.mul (X r) (Y r))) = K.zero := by
  have x2 : X (r + 2) = _ := hX r
  have x3 : X (r + 3) = _ := hX (r + 1)
  have x4 : X (r + 4) = _ := hX (r + 2)
  have y2 : Y (r + 2) = _ := hY r
  have y3 : Y (r + 3) = _ := hY (r + 1)
  have y4 : Y (r + 4) = _ := hY (r + 2)
  rw [x4, y4, x3, y3, x2, y2]
  generalize X (r + 1) = a1
  generalize X r = a0
  generalize Y (r + 1) = b1
  generalize Y r = b0
  lib_ring

theorem sym2_rec (P Q : R) (X : Nat → R) (hX : Rec K P Q X) (m : Nat) :
    K.add (K.add (K.add (X (m + 6)) (K.neg (K.mul (K.add (K.mul P P) (K.neg Q)) (X (m + 4)))))
      (K.mul (K.add (K.mul Q (K.mul P P)) (K.neg (K.mul Q Q))) (X (m + 2))))
      (K.neg (K.mul (K.mul Q (K.mul Q Q)) (X m))) = K.zero := by
  have x2 : X (m + 2) = _ := hX m
  have x3 : X (m + 3) = _ := hX (m + 1)
  have x4 : X (m + 4) = _ := hX (m + 2)
  have x5 : X (m + 5) = _ := hX (m + 3)
  have x6 : X (m + 6) = _ := hX (m + 4)
  rw [x6, x5, x4, x3, x2]
  generalize X (m + 1) = a1
  generalize X m = a0
  lib_ring

theorem eig_rec {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R) (heig : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) :
    Rec K l c (fun r => a (LibHeckeEigen.pp p r)) := fun r => LibHeckeEigen.eig_pow K hp c l a heig r

theorem hecke_rs {p : Nat} (hp : 0 < p) (c l c' l' : R) (a b : Nat → R)
    (ha : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (hb : ∀ n, LibHeckeOp.hk K p c' b n = K.mul l' (b n)) (r : Nat) :
    let u := fun s => K.mul (a (LibHeckeEigen.pp p s)) (b (LibHeckeEigen.pp p s))
    K.add (K.add (K.add (K.add (u (r + 4)) (K.neg (K.mul (K.mul l l') (u (r + 3)))))
      (K.mul (K.add (K.add (K.mul (K.mul l l) c') (K.mul (K.mul l' l') c)) (K.neg (K.mul (K.add K.one K.one) (K.mul c c'))))
        (u (r + 2))))
      (K.neg (K.mul (K.mul (K.mul c c') (K.mul l l')) (u (r + 1)))))
      (K.mul (K.mul (K.mul c c) (K.mul c' c')) (u r)) = K.zero :=
  rs_rec K l c l' c' _ _ (eig_rec K hp c l a ha) (eig_rec K hp c' l' b hb) r

theorem hecke_sym2 {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (ha : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (m : Nat) :
    let v := fun s => a (LibHeckeEigen.pp p s)
    K.add (K.add (K.add (v (m + 6)) (K.neg (K.mul (K.add (K.mul l l) (K.neg c)) (v (m + 4)))))
      (K.mul (K.add (K.mul c (K.mul l l)) (K.neg (K.mul c c))) (v (m + 2))))
      (K.neg (K.mul (K.mul c (K.mul c c)) (v m))) = K.zero :=
  sym2_rec K l c _ (eig_rec K hp c l a ha) m

end LibRSRec

#print axioms LibRSRec.rs_rec
#print axioms LibRSRec.sym2_rec
#print axioms LibRSRec.eig_rec
#print axioms LibRSRec.hecke_rs
#print axioms LibRSRec.hecke_sym2
