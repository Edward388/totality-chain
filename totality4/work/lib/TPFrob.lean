/-
  lib/TPFrob.lean — T46 shared library, cycle 821 (G781, G782, G784, G783): Frobenius on the truncated polynomial ring and mod-p congruences of eta products.

  TP N over a commutative ring K of characteristic p = k + 1 (prime, castN K p = 0):
    castN_iota      castN_T m = ι(castN_K m);  tp_char: castN_T p = 0
    pw_add, pw_pw   x^{a+b} = x^a x^b, (x^n)^m = x^{nm};  prodN_congr
    neg_one_p       (−1)^p = −1
    frob_one_sub    (1 − u)^p = 1 − u^p
    frob_eta        (1 − Xⁿ)^p = 1 − X^{np}
    eta_prod        Π_{n<M} (1 − X^{n+1})^p = Π_{n<M} (1 − X^{(n+1)p})       ((1 − qⁿ)⁵ ≡ 1 − q⁵ⁿ in agent1 G4(b))
  Lean 4 core only, no axioms.
-/
import lib.DirInt
import lib.Frob

namespace LibTPFrob
open DetChain LibRing LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

theorem castN_iota (N : Nat) : ∀ m, castN (tpR K N) m = iota K N (castN K m)
  | 0 => (iota_zero K N).symm
  | m + 1 => by
    show (tpR K N).add (tpR K N).one (castN (tpR K N) m) = iota K N (K.add K.one (castN K m))
    rw [iota_add, iota_one, castN_iota N m]

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hc in
theorem tp_char (N : Nat) : castN (tpR K N) (k + 1) = (tpR K N).zero := by
  rw [castN_iota, hc, iota_zero]

theorem pw_add {S : Type} (L : CRing S) (x : S) (a : Nat) : ∀ b, pw L x (a + b) = L.mul (pw L x a) (pw L x b)
  | 0 => by show pw L x a = L.mul (pw L x a) L.one; generalize pw L x a = y; lib_ring
  | b + 1 => by
    show L.mul (pw L x (a + b)) x = L.mul (pw L x a) (L.mul (pw L x b) x)
    rw [pw_add L x a b]; generalize pw L x a = y; generalize pw L x b = z; lib_ring

theorem pw_pw {S : Type} (L : CRing S) (x : S) (n : Nat) : ∀ m, pw L (pw L x n) m = pw L x (n * m)
  | 0 => rfl
  | m + 1 => by
    show L.mul (pw L (pw L x n) m) (pw L x n) = pw L x (n * m + n)
    rw [pw_pw L x n m, pw_add]

theorem prodN_congr {S : Type} (L : CRing S) : ∀ (M : Nat) (f g : Nat → S), (∀ n, f n = g n) →
    LibCircDet.prodN L f M = LibCircDet.prodN L g M
  | 0, _, _, _ => rfl
  | M + 1, f, g, h => by
    show L.mul (f 0) (LibCircDet.prodN L (fun n => f (n + 1)) M) = L.mul (g 0) (LibCircDet.prodN L (fun n => g (n + 1)) M)
    rw [h 0, prodN_congr L M _ _ (fun n => h (n + 1))]

include hp hc in
theorem neg_one_p {S : Type} (L : CRing S) (hcL : castN L (k + 1) = L.zero) : pw L (L.neg L.one) (k + 1) = L.neg L.one := by
  have h := LibFrob.frob_add L k hp hcL L.one (L.neg L.one)
  rw [LibTPHomogOnes.pw_one] at h
  have h0 : L.add L.one (L.neg L.one) = L.zero := L.add_neg L.one
  rw [h0, show pw L L.zero (k + 1) = L.zero from by show L.mul (pw L L.zero k) L.zero = L.zero; generalize pw L L.zero k = z; lib_ring] at h
  generalize pw L (L.neg L.one) (k + 1) = w at h ⊢
  lib_lc L [h] [L.neg L.one]

include hp hc in
/-- **(1 − u)^p = 1 − u^p.** -/
theorem frob_one_sub (N : Nat) (u : TP R N) :
    pw (tpR K N) ((tpR K N).add (tpR K N).one ((tpR K N).neg u)) (k + 1)
      = (tpR K N).add (tpR K N).one ((tpR K N).neg (pw (tpR K N) u (k + 1))) := by
  have hcT := tp_char K k hc N
  rw [LibFrob.frob_add (tpR K N) k hp hcT, LibTPHomogOnes.pw_one,
    show (tpR K N).neg u = (tpR K N).mul ((tpR K N).neg (tpR K N).one) u from by generalize tpR K N = T; lib_ring,
    LibFrob.frob_mul (tpR K N) k, neg_one_p K k hp hc (tpR K N) hcT]
  generalize pw (tpR K N) u (k + 1) = v; generalize tpR K N = T; lib_ring

include hp hc in
/-- **(1 − Xⁿ)^p = 1 − X^{np}.** -/
theorem frob_eta (N n : Nat) :
    pw (tpR K N) ((tpR K N).add (tpR K N).one ((tpR K N).neg (pw (tpR K N) (X K N) n))) (k + 1)
      = (tpR K N).add (tpR K N).one ((tpR K N).neg (pw (tpR K N) (X K N) (n * (k + 1)))) := by
  rw [frob_one_sub K k hp hc, pw_pw]

include hp hc in
/-- **Π (1 − X^{n+1})^p = Π (1 − X^{(n+1)p}).** -/
theorem eta_prod (N M : Nat) :
    LibCircDet.prodN (tpR K N) (fun n => pw (tpR K N) ((tpR K N).add (tpR K N).one ((tpR K N).neg (pw (tpR K N) (X K N) (n + 1)))) (k + 1)) M
      = LibCircDet.prodN (tpR K N) (fun n => (tpR K N).add (tpR K N).one ((tpR K N).neg (pw (tpR K N) (X K N) ((n + 1) * (k + 1))))) M := by
  exact prodN_congr (tpR K N) M _ _ (fun n => frob_eta K k hp hc N (n + 1))

end LibTPFrob

#print axioms LibTPFrob.frob_eta
#print axioms LibTPFrob.eta_prod

#print axioms LibTPFrob.castN_iota
#print axioms LibTPFrob.tp_char
#print axioms LibTPFrob.pw_add
#print axioms LibTPFrob.pw_pw
#print axioms LibTPFrob.prodN_congr
#print axioms LibTPFrob.neg_one_p
#print axioms LibTPFrob.frob_one_sub
