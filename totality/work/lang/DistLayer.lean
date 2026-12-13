/-
  lang/DistLayer — approximations of two distinct conjugates differ modulo a large power of ℓ (LGL P2d-0, T4,
  Tr23f-3g, K7c, MG9c-7b-2). In K[θ] = K[x]/(h) (deg h ≥ 1), let x, x′ approximate z / c and z′ / c′ modulo m,
      z = c x + ι m E,   z′ = c′ x′ + ι m E′,
  and let (z c′ − z′ c) b = ι D + ι m E″ (the relation of lang/DistNum read modulo m). If x ≡ x′ modulo m then m
  divides D in K                                                                                  (dist_layer)
  Over ℤ, a positive D = d + 1 is not divisible by ℓ^N once d + 1 < ℓ^N (no_dvd_big), and d < ℓ^d for ℓ ≥ 2
  (lt_pow); so modulo ℓ^(d+1) the approximations are not congruent                                (dist_layer_ne)
    dist_layer, lt_pow, no_dvd_big, dist_layer_ne
  Lean 4 core plus lang/DistMod, lang/LocDich, lib/IntRing; proofs by hand (lib_ring), no axioms.
-/
import lang.DistMod
import lang.LocDich
import lib.IntRing
import lib.RingTac

namespace DistLayer

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open MulMat (coord)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- **congruent approximations of two quotients with a relation up to D force m ∣ D.** -/
theorem dist_layer (hh : 1 ≤ h.length) (x x' z z' c c' b F E E' E'' : QT K Z h) (D m : R)
    (hxx : x = (qRing K Z h).add x' ((qRing K Z h).mul ((iota K Z h).f m) F))
    (hz : z = (qRing K Z h).add ((qRing K Z h).mul c x) ((qRing K Z h).mul ((iota K Z h).f m) E))
    (hz' : z' = (qRing K Z h).add ((qRing K Z h).mul c' x') ((qRing K Z h).mul ((iota K Z h).f m) E'))
    (hb : (qRing K Z h).mul ((qRing K Z h).add ((qRing K Z h).mul z c') ((qRing K Z h).neg ((qRing K Z h).mul z' c))) b
      = (qRing K Z h).add ((iota K Z h).f D) ((qRing K Z h).mul ((iota K Z h).f m) E'')) :
    D = K.mul m (coord K Z h 0 ((qRing K Z h).add ((qRing K Z h).mul ((qRing K Z h).add
      ((qRing K Z h).add ((qRing K Z h).mul ((qRing K Z h).mul c c') F) ((qRing K Z h).mul E c'))
      ((qRing K Z h).neg ((qRing K Z h).mul E' c))) b) ((qRing K Z h).neg E''))) := by
  apply DistMod.scal_dvd K Z h hh D m
  rw [hz, hz', hxx] at hb
  have e : (iota K Z h).f D
      = (qRing K Z h).add ((qRing K Z h).add ((iota K Z h).f D) ((qRing K Z h).mul ((iota K Z h).f m) E''))
          ((qRing K Z h).neg ((qRing K Z h).mul ((iota K Z h).f m) E'')) := by lib_ring
  rw [e, ← hb]
  lib_ring

end

/-- d < (l′ + 2)^d. -/
theorem lt_pow (l' : Nat) : ∀ d : Nat, d < (l' + 2) ^ d
  | 0 => Nat.zero_lt_one
  | d + 1 => by
    have ih := lt_pow l' d
    have hp : 1 ≤ (l' + 2) ^ d := Nat.lt_of_le_of_lt (Nat.zero_le d) ih
    have h1 : d + 1 + 1 ≤ (l' + 2) ^ d + (l' + 2) ^ d := Nat.add_le_add ih hp
    have h2 : (l' + 2) ^ d + (l' + 2) ^ d ≤ ((l' + 2) ^ d * l' + (l' + 2) ^ d) + (l' + 2) ^ d :=
      Nat.add_le_add_right (Nat.le_add_left ((l' + 2) ^ d) ((l' + 2) ^ d * l')) ((l' + 2) ^ d)
    exact Nat.le_trans h1 h2

/-- **a positive integer is not a multiple of a larger natural number.** -/
theorem no_dvd_big (d M : Nat) (hM : d + 1 < M) (q : Int) (e : Int.ofNat (d + 1) = intR.mul (Int.ofNat M) q) : False := by
  cases q with
  | ofNat n =>
    have e2 : d + 1 = M * n := Int.ofNat.inj e
    cases n with
    | zero => exact Nat.noConfusion e2
    | succ n' =>
      have h3 : M * 1 ≤ M * (n' + 1) := Nat.mul_le_mul (Nat.le_refl M) (Nat.succ_le_succ (Nat.zero_le n'))
      rw [Nat.mul_one] at h3
      have h4 : M ≤ d + 1 := by
        rw [e2]
        exact h3
      exact Nat.lt_irrefl M (Nat.lt_of_le_of_lt h4 hM)
  | negSucc n =>
    have e2 : Int.ofNat (d + 1) = Int.negOfNat (M * Nat.succ n) := e
    cases hk : M * Nat.succ n with
    | zero =>
      rw [hk] at e2
      exact Nat.noConfusion (Int.ofNat.inj e2)
    | succ k =>
      rw [hk] at e2
      exact Int.noConfusion e2

/-- **approximations of two distinct conjugates are not congruent modulo ℓ^(d+1).** -/
theorem dist_layer_ne (g : List Int) (hg : 1 ≤ g.length) (l' d : Nat) (x x' z z' c c' b E E' E'' : QT intR LocDich.intZT g)
    (hz : z = (qRing intR LocDich.intZT g).add ((qRing intR LocDich.intZT g).mul c x)
      ((qRing intR LocDich.intZT g).mul ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ (d + 1)))) E))
    (hz' : z' = (qRing intR LocDich.intZT g).add ((qRing intR LocDich.intZT g).mul c' x')
      ((qRing intR LocDich.intZT g).mul ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ (d + 1)))) E'))
    (hb : (qRing intR LocDich.intZT g).mul ((qRing intR LocDich.intZT g).add ((qRing intR LocDich.intZT g).mul z c')
        ((qRing intR LocDich.intZT g).neg ((qRing intR LocDich.intZT g).mul z' c))) b
      = (qRing intR LocDich.intZT g).add ((iota intR LocDich.intZT g).f (Int.ofNat (d + 1)))
          ((qRing intR LocDich.intZT g).mul ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ (d + 1)))) E''))
    (F : QT intR LocDich.intZT g)
    (hxx : x = (qRing intR LocDich.intZT g).add x'
      ((qRing intR LocDich.intZT g).mul ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ (d + 1)))) F)) : False :=
  no_dvd_big d ((l' + 2) ^ (d + 1)) (lt_pow l' (d + 1)) _
    (dist_layer intR LocDich.intZT g hg x x' z z' c c' b F E E' E'' (Int.ofNat (d + 1))
      (Int.ofNat ((l' + 2) ^ (d + 1))) hxx hz hz' hb)

end DistLayer

#print axioms DistLayer.dist_layer
#print axioms DistLayer.lt_pow
#print axioms DistLayer.no_dvd_big
#print axioms DistLayer.dist_layer_ne
