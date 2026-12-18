/-
  lib/RSPair.lean — T46 shared library: the Rankin–Selberg series Σ chi_n(t1, d1) chi_n(t2, d2) X^n of two SU(2)/GL2
  characters.
    c1 = t1 t2, c2 = t1^2 d2 + t2^2 d1 − 2 d1 d2, c3 = d1 d2 t1 t2, c4 = d1^2 d2^2   (lib/RS22Coef)
    rs4_rec       w_(n+4) = c1 w_(n+3) − c2 w_(n+2) + c3 w_(n+1) − c4 w_n,   w_n = chi_n(t1, d1) chi_n(t2, d2)
    rec4_sum      Q(X) Σ_(k<n+4) w_k X^k = (cubic head) − (four boundary terms) for any such recurrence,
                  Q(X) = 1 − c1 X + c2 X^2 − c3 X^3 + c4 X^4
    rs4_euler     for w = chi(A) chi(B) the head is 1 − d1 d2 X^2
    rs12_bnd      |t_i| ≤ 2σ_i, r = σ1 σ2 X ≤ 1  ⇒  |(1 − r)^3 Σ_(k<n) w_k(t1, σ1^2, t2, σ2^2) X^k| ≤ 1 + r
    qrs12_bnd     over Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiLBound2

namespace LibRSPair
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom LibORingMom2 LibRing LibChiRamLin

section
variable {R : Type} (K : DetChain.CRing R)

def w (t1 d1 t2 d2 : R) (n : Nat) : R := K.mul (LibSU2Char.chi K t1 d1 n) (LibSU2Char.chi K t2 d2 n)

def c1 (t1 t2 : R) : R := K.mul t1 t2
def c2 (t1 d1 t2 d2 : R) : R :=
  K.add (K.add (K.mul (K.mul t1 t1) d2) (K.mul (K.mul t2 t2) d1)) (K.neg (K.add (K.mul d1 d2) (K.mul d1 d2)))
def c3 (t1 d1 t2 d2 : R) : R := K.mul (K.mul d1 d2) (K.mul t1 t2)
def c4 (d1 d2 : R) : R := K.mul (K.mul d1 d1) (K.mul d2 d2)

theorem rs4_rec (t1 d1 t2 d2 : R) (n : Nat) :
    w K t1 d1 t2 d2 (n + 4) = K.add (K.add (K.add (K.mul (c1 K t1 t2) (w K t1 d1 t2 d2 (n + 3)))
      (K.neg (K.mul (c2 K t1 d1 t2 d2) (w K t1 d1 t2 d2 (n + 2))))) (K.mul (c3 K t1 d1 t2 d2) (w K t1 d1 t2 d2 (n + 1))))
      (K.neg (K.mul (c4 K d1 d2) (w K t1 d1 t2 d2 n))) := by
  unfold w c1 c2 c3 c4
  rw [show n + 4 = (n + 2) + 2 from rfl, LibSU2Char.chi_rec K t1 d1 (n + 2), LibSU2Char.chi_rec K t2 d2 (n + 2),
    show n + 2 + 1 = (n + 1) + 2 from rfl, show n + 3 = (n + 1) + 2 from rfl,
    LibSU2Char.chi_rec K t1 d1 (n + 1), LibSU2Char.chi_rec K t2 d2 (n + 1),
    LibSU2Char.chi_rec K t1 d1 n, LibSU2Char.chi_rec K t2 d2 n]
  generalize LibSU2Char.chi K t1 d1 (n + 1) = a1; generalize LibSU2Char.chi K t1 d1 n = a0
  generalize LibSU2Char.chi K t2 d2 (n + 1) = b1; generalize LibSU2Char.chi K t2 d2 n = b0
  lib_ring

/-- 1 − c1 X + c2 X^2 − c3 X^3 + c4 X^4. -/
def Q4 (e1 e2 e3 e4 X : R) : R :=
  K.add (K.add (K.add (K.add K.one (K.neg (K.mul e1 X))) (K.mul e2 (K.mul X X))) (K.neg (K.mul e3 (K.mul X (K.mul X X)))))
    (K.mul e4 (K.mul (K.mul X X) (K.mul X X)))

/-- cubic head. -/
def H4 (e1 e2 e3 X : R) (v : Nat → R) : R :=
  K.add (K.add (K.add (v 0) (K.mul (K.add (v 1) (K.neg (K.mul e1 (v 0)))) X))
    (K.mul (K.add (K.add (v 2) (K.neg (K.mul e1 (v 1)))) (K.mul e2 (v 0))) (K.mul X X)))
    (K.mul (K.add (K.add (K.add (v 3) (K.neg (K.mul e1 (v 2)))) (K.mul e2 (v 1))) (K.neg (K.mul e3 (v 0)))) (K.mul X (K.mul X X)))

/-- four boundary terms at N = n + 4. -/
def T4 (e2 e3 e4 X : R) (v : Nat → R) (n : Nat) : R :=
  K.add (K.add (K.add (K.neg (K.mul (v (n + 4)) (LibRing.pw K X (n + 4))))
    (K.mul (K.add (K.add (K.mul e2 (v (n + 3))) (K.neg (K.mul e3 (v (n + 2))))) (K.mul e4 (v (n + 1)))) (LibRing.pw K X (n + 5))))
    (K.mul (K.add (K.neg (K.mul e3 (v (n + 3)))) (K.mul e4 (v (n + 2)))) (LibRing.pw K X (n + 6))))
    (K.mul (K.mul e4 (v (n + 3))) (LibRing.pw K X (n + 7)))

theorem rec4_sum (e1 e2 e3 e4 X : R) (v : Nat → R)
    (hv : ∀ n, v (n + 4) = K.add (K.add (K.add (K.mul e1 (v (n + 3))) (K.neg (K.mul e2 (v (n + 2))))) (K.mul e3 (v (n + 1))))
      (K.neg (K.mul e4 (v n)))) :
    ∀ n, K.mul (Q4 K e1 e2 e3 e4 X) (sN K (LibRSChiSq.ws K v X) (n + 4)) = K.add (H4 K e1 e2 e3 X v) (T4 K e2 e3 e4 X v n)
  | 0 => by
    unfold H4 T4
    rw [hv 0]
    show K.mul (Q4 K e1 e2 e3 e4 X) (K.add (K.add (K.add (K.add K.zero (K.mul (v 0) K.one)) (K.mul (v 1) (K.mul K.one X)))
        (K.mul (v 2) (K.mul (K.mul K.one X) X))) (K.mul (v 3) (K.mul (K.mul (K.mul K.one X) X) X))) = _
    show _ = K.add _ (K.add (K.add (K.add (K.neg (K.mul _ (K.mul (K.mul (K.mul (K.mul K.one X) X) X) X)))
      (K.mul _ (K.mul (K.mul (K.mul (K.mul (K.mul K.one X) X) X) X) X)))
      (K.mul _ (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one X) X) X) X) X) X)))
      (K.mul _ (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one X) X) X) X) X) X) X)))
    unfold Q4
    generalize v 0 = a0; generalize v 1 = a1; generalize v 2 = a2; generalize v 3 = a3
    lib_ring
  | n + 1 => by
    show K.mul (Q4 K e1 e2 e3 e4 X) (K.add (sN K (LibRSChiSq.ws K v X) (n + 4)) (LibRSChiSq.ws K v X (n + 4))) = _
    rw [show K.mul (Q4 K e1 e2 e3 e4 X) (K.add (sN K (LibRSChiSq.ws K v X) (n + 4)) (LibRSChiSq.ws K v X (n + 4)))
      = K.add (K.mul (Q4 K e1 e2 e3 e4 X) (sN K (LibRSChiSq.ws K v X) (n + 4))) (K.mul (Q4 K e1 e2 e3 e4 X) (LibRSChiSq.ws K v X (n + 4)))
      from by lib_ring, rec4_sum e1 e2 e3 e4 X v hv n]
    unfold T4
    rw [show n + 1 + 4 = n + 5 from rfl, hv (n + 1)]
    show K.add (K.add (H4 K e1 e2 e3 X v) (K.add (K.add (K.add (K.neg (K.mul (v (n + 4)) (LibRing.pw K X (n + 4))))
        (K.mul (K.add (K.add (K.mul e2 (v (n + 3))) (K.neg (K.mul e3 (v (n + 2))))) (K.mul e4 (v (n + 1)))) (K.mul (LibRing.pw K X (n + 4)) X)))
        (K.mul (K.add (K.neg (K.mul e3 (v (n + 3)))) (K.mul e4 (v (n + 2)))) (K.mul (K.mul (LibRing.pw K X (n + 4)) X) X)))
        (K.mul (K.mul e4 (v (n + 3))) (K.mul (K.mul (K.mul (LibRing.pw K X (n + 4)) X) X) X))))
      (K.mul (Q4 K e1 e2 e3 e4 X) (K.mul (v (n + 4)) (LibRing.pw K X (n + 4))))
      = K.add (H4 K e1 e2 e3 X v) (K.add (K.add (K.add
        (K.neg (K.mul (K.add (K.add (K.add (K.mul e1 (v (n + 4))) (K.neg (K.mul e2 (v (n + 3))))) (K.mul e3 (v (n + 2)))) (K.neg (K.mul e4 (v (n + 1)))))
          (K.mul (LibRing.pw K X (n + 4)) X)))
        (K.mul (K.add (K.add (K.mul e2 (v (n + 4))) (K.neg (K.mul e3 (v (n + 3))))) (K.mul e4 (v (n + 2)))) (K.mul (K.mul (LibRing.pw K X (n + 4)) X) X)))
        (K.mul (K.add (K.neg (K.mul e3 (v (n + 4)))) (K.mul e4 (v (n + 3)))) (K.mul (K.mul (K.mul (LibRing.pw K X (n + 4)) X) X) X)))
        (K.mul (K.mul e4 (v (n + 4))) (K.mul (K.mul (K.mul (K.mul (LibRing.pw K X (n + 4)) X) X) X) X)))
    unfold Q4
    generalize H4 K e1 e2 e3 X v = H
    generalize v (n + 4) = a4; generalize v (n + 3) = a3; generalize v (n + 2) = a2; generalize v (n + 1) = a1
    generalize LibRing.pw K X (n + 4) = P
    lib_ring

/-- **The Rankin–Selberg series of two characters.** -/
theorem rs4_euler (t1 d1 t2 d2 X : R) (n : Nat) :
    K.mul (Q4 K (c1 K t1 t2) (c2 K t1 d1 t2 d2) (c3 K t1 d1 t2 d2) (c4 K d1 d2) X) (sN K (LibRSChiSq.ws K (w K t1 d1 t2 d2) X) (n + 4))
      = K.add (K.add K.one (K.neg (K.mul (K.mul d1 d2) (K.mul X X))))
          (T4 K (c2 K t1 d1 t2 d2) (c3 K t1 d1 t2 d2) (c4 K d1 d2) X (w K t1 d1 t2 d2) n) := by
  rw [rec4_sum K _ _ _ _ X _ (rs4_rec K t1 d1 t2 d2) n]
  have hh : H4 K (c1 K t1 t2) (c2 K t1 d1 t2 d2) (c3 K t1 d1 t2 d2) X (w K t1 d1 t2 d2) = K.add K.one (K.neg (K.mul (K.mul d1 d2) (K.mul X X))) := by
    unfold H4 w c1 c2 c3
    show K.add (K.add (K.add (K.mul K.one K.one) (K.mul (K.add (K.mul (LibSU2Char.chi K t1 d1 1) (LibSU2Char.chi K t2 d2 1)) (K.neg (K.mul (K.mul t1 t2) (K.mul K.one K.one)))) X)) _) _ = _
    rw [LibChiEvenOdd.chi3', LibChiEvenOdd.chi3', LibChiEvenOdd.chi2', LibChiEvenOdd.chi2', LibChiEvenOdd.chi1, LibChiEvenOdd.chi1,
      LibSU2Char.chi_zero, LibSU2Char.chi_zero]
    lib_ring
  rw [hh]
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Rankin–Selberg of two characters under the Deligne bound.** -/
theorem rs12_bnd (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ1 t1 σ2 t2 X : R) (h1 : O.le K.zero σ1) (h2 : O.le K.zero σ2)
    (ht1 : Bnd K O (K.add σ1 σ1) t1) (ht2 : Bnd K O (K.add σ2 σ2) t2) (hX : O.le K.zero X)
    (hr : O.le (K.mul (K.mul σ1 σ2) X) K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add K.one (K.mul (K.mul σ1 σ2) X))
      (K.mul (K.mul (om K (K.mul (K.mul σ1 σ2) X)) (K.mul (om K (K.mul (K.mul σ1 σ2) X)) (om K (K.mul (K.mul σ1 σ2) X))))
        (sN K (LibRSChiSq.ws K (w K t1 (K.mul σ1 σ1) t2 (K.mul σ2 σ2)) X) n)) := by
  have hr0 : O.le K.zero (K.mul (K.mul σ1 σ2) X) := O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 h2) hX
  have hk : ∀ k, Bnd K O (wt K K.one (K.add K.one K.one) K.one (K.mul (K.mul σ1 σ2) X) k)
      (LibRSChiSq.ws K (w K t1 (K.mul σ1 σ1) t2 (K.mul σ2 σ2)) X k) := by
    intro k
    have b := bnd_mul K O (ram_lin K O hdec σ1 t1 h1 ht1 h01 k) (ram_lin K O hdec σ2 t2 h2 ht2 h01 k)
    have b2 := bnd_scale K O (pow_nn K O X hX h01 k) b
    have e1 : K.mul (LibRing.pw K X k) (K.mul (LibSU2Char.chi K t1 (K.mul σ1 σ1) k) (LibSU2Char.chi K t2 (K.mul σ2 σ2) k))
        = LibRSChiSq.ws K (w K t1 (K.mul σ1 σ1) t2 (K.mul σ2 σ2)) X k := by
      show _ = K.mul (K.mul (LibSU2Char.chi K t1 (K.mul σ1 σ1) k) (LibSU2Char.chi K t2 (K.mul σ2 σ2) k)) (LibRing.pw K X k); lib_ring
    have e2 : K.mul (LibRing.pw K X k) (K.mul (K.mul (castN K (k + 1)) (LibRing.pw K σ1 k)) (K.mul (castN K (k + 1)) (LibRing.pw K σ2 k)))
        = wt K K.one (K.add K.one K.one) K.one (K.mul (K.mul σ1 σ2) X) k := by
      unfold wt LibORingMom.mt mt2
      rw [LibORingRecGeo.pw_mul, LibORingRecGeo.pw_mul]
      show K.mul (LibRing.pw K X k) (K.mul (K.mul (K.add K.one (castN K k)) (LibRing.pw K σ1 k)) (K.mul (K.add K.one (castN K k)) (LibRing.pw K σ2 k))) = _
      generalize LibRing.pw K X k = P; generalize LibRing.pw K σ1 k = S1; generalize LibRing.pw K σ2 k = S2; generalize castN K k = c
      lib_ring
    rw [e1, e2] at b2; exact b2
  have hd' := poly_dom K O K.one (K.add K.one K.one) K.one _ _ h01 (le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h01 h01)) h01
    hr0 hr h01 hk n
  have e : K.add (K.add (K.mul K.one (K.mul (om K (K.mul (K.mul σ1 σ2) X)) (om K (K.mul (K.mul σ1 σ2) X))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul σ1 σ2) X) (om K (K.mul (K.mul σ1 σ2) X)))))
      (K.mul K.one (K.mul (K.mul (K.mul σ1 σ2) X) (K.add K.one (K.mul (K.mul σ1 σ2) X)))) = K.add K.one (K.mul (K.mul σ1 σ2) X) := by
    unfold om; lib_ring
  rw [e] at hd'; exact hd'
end

open LibRat LibRatORing in
theorem qrs12_bnd (σ1 t1 σ2 t2 X : Q) (h1 : ratO.le ratR.zero σ1) (h2 : ratO.le ratR.zero σ2)
    (ht1 : Bnd ratR ratO (ratR.add σ1 σ1) t1) (ht2 : Bnd ratR ratO (ratR.add σ2 σ2) t2) (hX : ratO.le ratR.zero X)
    (hr : ratO.le (ratR.mul (ratR.mul σ1 σ2) X) ratR.one) (n : Nat) :
    Bnd ratR ratO (ratR.add ratR.one (ratR.mul (ratR.mul σ1 σ2) X))
      (ratR.mul (ratR.mul (om ratR (ratR.mul (ratR.mul σ1 σ2) X)) (ratR.mul (om ratR (ratR.mul (ratR.mul σ1 σ2) X)) (om ratR (ratR.mul (ratR.mul σ1 σ2) X))))
        (sN ratR (LibRSChiSq.ws ratR (w ratR t1 (ratR.mul σ1 σ1) t2 (ratR.mul σ2 σ2)) X) n)) :=
  rs12_bnd ratR ratO rat_dec σ1 t1 σ2 t2 X h1 h2 ht1 ht2 hX hr LibQBnd.q01 n

end LibRSPair

#print axioms LibRSPair.rs4_rec
#print axioms LibRSPair.rec4_sum
#print axioms LibRSPair.rs4_euler
#print axioms LibRSPair.rs12_bnd
#print axioms LibRSPair.qrs12_bnd
