/-
  lib/RecDecim.lean — T46 shared library (G1495–G1497, agent1 Sym^k): decimation of second-order linear recursions.

  For X with X(n+2) = P·X(n+1) − Q·X(n) (LibLucasSeq.Rec), U, V the Lucas sequences of (P, Q):
    W, rec_W   W(n) = U(n+1) − P·U(n)   (W 0 = 1, W 1 = 0)
    rep        X(n) = X(0)·W(n) + X(1)·U(n)
    decim      V_k·X(m+k) = X(m+2k) + Q^k·X(m)          (every k, m)
    norm_U     normalized T_p-eigenvector: a(p^r) = U_(r+1)(λ, c)
    hecke_decim  a T_p-eigenvector (eigenvalue λ, factor c):
                 V_k(λ, c)·a(p^(m+k)) = a(p^(m+2k)) + c^k·a(p^m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LucasMore
import lib.RSRec

namespace LibRecDecim
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R) (P Q : R)

def W (n : Nat) : R := K.add (K.mul K.one (U K P Q (1 + n))) (K.mul (K.neg P) (U K P Q n))

theorem rec_W : Rec K P Q (W K P Q) :=
  rec_lin K P Q K.one (K.neg P) _ _ (rec_shift K P Q _ (rec_U K P Q) 1) (rec_U K P Q)

theorem rep (X : Nat → R) (hX : Rec K P Q X) (n : Nat) :
    X n = K.add (K.mul (X 0) (W K P Q n)) (K.mul (X 1) (U K P Q n)) :=
  uniq K P Q X _ hX (rec_lin K P Q (X 0) (X 1) _ _ (rec_W K P Q) (rec_U K P Q))
    (by show X 0 = K.add (K.mul (X 0) (K.add (K.mul K.one K.one) (K.mul (K.neg P) K.zero))) (K.mul (X 1) K.zero)
        generalize X 0 = a; generalize X 1 = b; lib_ring)
    (by show X 1 = K.add (K.mul (X 0) (K.add (K.mul K.one (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero))))
          (K.mul (K.neg P) K.one))) (K.mul (X 1) K.one)
        generalize X 0 = a; generalize X 1 = b; lib_ring) n

theorem decim (X : Nat → R) (hX : Rec K P Q X) (k m : Nat) :
    K.mul (V K P Q k) (X (k + m)) = K.add (X (k + k + m)) (K.mul (pw K Q k) (X m)) := by
  rw [rep K P Q X hX (k + m), rep K P Q X hX (k + k + m), rep K P Q X hX m]
  unfold W
  have u1 := LibLucasMore.U_mul K P Q k m
  have u2 := LibLucasMore.U_mul K P Q k (1 + m)
  rw [show k + (1 + m) = 1 + (k + m) by lib_nat, show k + k + (1 + m) = 1 + (k + k + m) by lib_nat] at u2
  have e : K.mul (V K P Q k) (K.add (K.mul (X 0) (K.add (K.mul K.one (U K P Q (1 + (k + m))))
        (K.mul (K.neg P) (U K P Q (k + m))))) (K.mul (X 1) (U K P Q (k + m))))
      = K.add (K.mul (X 0) (K.add (K.mul (U K P Q (1 + (k + m))) (V K P Q k))
          (K.mul (K.neg P) (K.mul (U K P Q (k + m)) (V K P Q k))))) (K.mul (X 1) (K.mul (U K P Q (k + m)) (V K P Q k))) := by
    generalize V K P Q k = v; generalize X 0 = a; generalize X 1 = b
    generalize U K P Q (1 + (k + m)) = s; generalize U K P Q (k + m) = t; lib_ring
  rw [e, u1, u2]
  generalize X 0 = a; generalize X 1 = b; generalize pw K Q k = q
  generalize U K P Q (1 + (k + k + m)) = s1; generalize U K P Q (k + k + m) = s0
  generalize U K P Q (1 + m) = t1; generalize U K P Q m = t0
  lib_ring

theorem hecke_decim {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (k m : Nat) :
    K.mul (V K l c k) (a (LibHeckeEigen.pp p (k + m)))
      = K.add (a (LibHeckeEigen.pp p (k + k + m))) (K.mul (pw K c k) (a (LibHeckeEigen.pp p m))) :=
  decim K l c (fun r => a (LibHeckeEigen.pp p r)) (LibRSRec.eig_rec K hp c l a heig) k m

theorem norm_U {p : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, LibHeckeOp.hk K p c a n = K.mul l (a n)) (h1 : a 1 = K.one) (r : Nat) :
    a (LibHeckeEigen.pp p r) = U K l c (1 + r) :=
  uniq K l c _ _ (LibRSRec.eig_rec K (Nat.lt_trans (Nat.zero_lt_succ 0) hp1) c l a heig) (rec_shift K l c _ (rec_U K l c) 1)
    (by show a 1 = K.one; exact h1)
    (by
      show a (p * 1) = K.add (K.mul l K.one) (K.neg (K.mul c K.zero))
      rw [Nat.mul_one, LibHeckeEigen.eig_one K hp1 c l a heig h1]
      lib_ring) r

end LibRecDecim

#print axioms LibRecDecim.rec_W
#print axioms LibRecDecim.rep
#print axioms LibRecDecim.decim
#print axioms LibRecDecim.hecke_decim
#print axioms LibRecDecim.norm_U
