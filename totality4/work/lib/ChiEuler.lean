/-
  lib/ChiEuler.lean — T46 shared library: partial sums of the local Euler series of SU(2)/GL2 characters.
  With E(s) = 1 − t s + d s^2 and chi_k = chi_k(t, d) (lib/SU2Char):
    chi_euler     E(s) Σ_(k≤n) chi_k s^k = 1 − chi_(n+1) s^(n+1) + d chi_n s^(n+2)
    euler_split   t = a + b, d = a b  ⇒  E(s) = (1 − a s)(1 − b s)
    euler_tail    |t| ≤ T ≤ ρ, |d| ≤ D, Tρ + D ≤ ρ^2, s ≥ 0  ⇒
                  |E(s) Σ_(k≤n) chi_k s^k − 1| ≤ (ρ s)^(n+1) + D s^2 (ρ s)^n
    euler_tail_su2  d = 1, |t| ≤ 2 ≤ ρ, 2ρ + 1 ≤ ρ^2
    qeuler_tail   over Q with T = 2, D = 1, ρ = 5/2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingRecGeo

namespace LibChiEuler
open DetChain YMChain LibORingBnd LibORingBnd2 LibORingGeo LibORingRecGeo LibRing

section
variable {R : Type} (K : DetChain.CRing R)

/-- the local Euler factor 1 − t s + d s^2. -/
def E (t d s : R) : R := K.add (K.add K.one (K.neg (K.mul t s))) (K.mul d (K.mul s s))

/-- chi_k s^k. -/
def cs (t d s : R) (k : Nat) : R := K.mul (LibSU2Char.chi K t d k) (LibRing.pw K s k)

theorem chi_euler (t d s : R) : ∀ n : Nat,
    K.mul (E K t d s) (sN K (cs K t d s) (n + 1))
      = K.add (K.add K.one (K.neg (K.mul (LibSU2Char.chi K t d (n + 1)) (LibRing.pw K s (n + 1)))))
          (K.mul d (K.mul (LibSU2Char.chi K t d n) (LibRing.pw K s (n + 2))))
  | 0 => by
    show K.mul (E K t d s) (K.add K.zero (K.mul K.one K.one))
      = K.add (K.add K.one (K.neg (K.mul (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) (K.mul K.one s))))
          (K.mul d (K.mul K.one (K.mul (K.mul K.one s) s)))
    unfold E; lib_ring
  | n + 1 => by
    show K.mul (E K t d s) (K.add (sN K (cs K t d s) (n + 1)) (cs K t d s (n + 1))) = _
    rw [show K.mul (E K t d s) (K.add (sN K (cs K t d s) (n + 1)) (cs K t d s (n + 1)))
      = K.add (K.mul (E K t d s) (sN K (cs K t d s) (n + 1))) (K.mul (E K t d s) (cs K t d s (n + 1))) from by lib_ring,
      chi_euler t d s n]
    show _ = K.add (K.add K.one (K.neg (K.mul (LibSU2Char.chi K t d (n + 2)) (K.mul (LibRing.pw K s (n + 1)) s))))
      (K.mul d (K.mul (LibSU2Char.chi K t d (n + 1)) (K.mul (K.mul (LibRing.pw K s (n + 1)) s) s)))
    rw [LibSU2Char.chi_rec]
    show K.add (K.add (K.add K.one (K.neg (K.mul (LibSU2Char.chi K t d (n + 1)) (LibRing.pw K s (n + 1)))))
        (K.mul d (K.mul (LibSU2Char.chi K t d n) (K.mul (LibRing.pw K s (n + 1)) s))))
      (K.mul (E K t d s) (K.mul (LibSU2Char.chi K t d (n + 1)) (LibRing.pw K s (n + 1)))) = _
    unfold E
    generalize LibSU2Char.chi K t d (n + 1) = a; generalize LibSU2Char.chi K t d n = b
    generalize LibRing.pw K s (n + 1) = P
    lib_ring

theorem euler_split (a b s : R) :
    E K (K.add a b) (K.mul a b) s = K.mul (K.add K.one (K.neg (K.mul a s))) (K.add K.one (K.neg (K.mul b s))) := by
  unfold E; lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Tail of the local Euler series.** -/
theorem euler_tail (T D ρ t d s : R) (ht : Bnd K O T t) (hd : Bnd K O D d) (hTρ : O.le T ρ)
    (hq : O.le (K.add (K.mul T ρ) D) (K.mul ρ ρ)) (hs : O.le K.zero s) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add (LibRing.pw K (K.mul ρ s) (n + 1)) (K.mul (K.mul D (K.mul s s)) (LibRing.pw K (K.mul ρ s) n)))
      (K.add (K.mul (E K t d s) (sN K (cs K t d s) (n + 1))) (K.neg K.one)) := by
  rw [chi_euler]
  have g1 := bnd_scale K O (pow_nn K O s hs h01 (n + 1)) (chi_geo K O T D ρ t d ht hd hTρ hq h01 (n + 1))
  have g0 := bnd_mul K O hd (bnd_scale K O (pow_nn K O s hs h01 (n + 2)) (chi_geo K O T D ρ t d ht hd hTρ hq h01 n))
  have h := bnd_add K O (bnd_neg K O g1) g0
  have e1 : K.add (K.mul (LibRing.pw K s (n + 1)) (LibRing.pw K ρ (n + 1))) (K.mul D (K.mul (LibRing.pw K s (n + 2)) (LibRing.pw K ρ n)))
      = K.add (LibRing.pw K (K.mul ρ s) (n + 1)) (K.mul (K.mul D (K.mul s s)) (LibRing.pw K (K.mul ρ s) n)) := by
    rw [pw_mul, pw_mul]
    show K.add (K.mul (LibRing.pw K s (n + 1)) (LibRing.pw K ρ (n + 1))) (K.mul D (K.mul (K.mul (LibRing.pw K s (n + 1)) s) (LibRing.pw K ρ n)))
      = K.add (K.mul (LibRing.pw K ρ (n + 1)) (LibRing.pw K s (n + 1))) (K.mul (K.mul D (K.mul s s)) (K.mul (LibRing.pw K ρ n) (LibRing.pw K s n)))
    show K.add (K.mul (K.mul (LibRing.pw K s n) s) (K.mul (LibRing.pw K ρ n) ρ)) (K.mul D (K.mul (K.mul (K.mul (LibRing.pw K s n) s) s) (LibRing.pw K ρ n)))
      = K.add (K.mul (K.mul (LibRing.pw K ρ n) ρ) (K.mul (LibRing.pw K s n) s)) (K.mul (K.mul D (K.mul s s)) (K.mul (LibRing.pw K ρ n) (LibRing.pw K s n)))
    lib_ring
  have e2 : K.add (K.neg (K.mul (LibRing.pw K s (n + 1)) (LibSU2Char.chi K t d (n + 1)))) (K.mul d (K.mul (LibRing.pw K s (n + 2)) (LibSU2Char.chi K t d n)))
      = K.add (K.add (K.add K.one (K.neg (K.mul (LibSU2Char.chi K t d (n + 1)) (LibRing.pw K s (n + 1)))))
          (K.mul d (K.mul (LibSU2Char.chi K t d n) (LibRing.pw K s (n + 2))))) (K.neg K.one) := by lib_ring
  rw [e1, e2] at h; exact h

theorem euler_tail_su2 (ρ t s : R) (ht : Bnd K O (K.add K.one K.one) t) (h2ρ : O.le (K.add K.one K.one) ρ)
    (hq : O.le (K.add (K.mul (K.add K.one K.one) ρ) K.one) (K.mul ρ ρ)) (hs : O.le K.zero s) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add (LibRing.pw K (K.mul ρ s) (n + 1)) (K.mul (K.mul K.one (K.mul s s)) (LibRing.pw K (K.mul ρ s) n)))
      (K.add (K.mul (E K t K.one s) (sN K (cs K t K.one s) (n + 1))) (K.neg K.one)) :=
  euler_tail K O _ K.one ρ t K.one s ht (bnd_one K O h01) h2ρ hq hs h01 n
end

open LibRat LibRatORing LibLDLCheck in
theorem qeuler_tail (t d s : Q) (ht : Bnd ratR ratO (mkQ 2 0) t) (hd : Bnd ratR ratO ratR.one d) (hs : ratO.le ratR.zero s) (n : Nat) :
    Bnd ratR ratO (ratR.add (LibRing.pw ratR (ratR.mul (mkQ 5 1) s) (n + 1)) (ratR.mul (ratR.mul ratR.one (ratR.mul s s)) (LibRing.pw ratR (ratR.mul (mkQ 5 1) s) n)))
      (ratR.add (ratR.mul (E ratR t d s) (sN ratR (cs ratR t d s) (n + 1))) (ratR.neg ratR.one)) :=
  euler_tail ratR ratO (mkQ 2 0) ratR.one (mkQ 5 1) t d s ht hd (LibQBnd.qle_check _ _ rfl) (LibQBnd.qle_check _ _ rfl) hs LibQBnd.q01 n

end LibChiEuler

#print axioms LibChiEuler.chi_euler
#print axioms LibChiEuler.euler_split
#print axioms LibChiEuler.euler_tail
#print axioms LibChiEuler.euler_tail_su2
#print axioms LibChiEuler.qeuler_tail
