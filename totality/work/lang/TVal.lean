/-
  lang/TVal — the valuation bound for t = φ(θ) in the layer ℤ[y]/(G) (LGL P2d-0, T4, K7c, MG9d-3b-2, toward the
  root dichotomy of Tower.galois). Let t^e = ι(ℓ) F′ (Dedekind's form G(θ) = t^e + ℓ F(θ) = 0, F′ = −F(θ)) with F′
  a unit modulo every power of ℓ (lang/UnitNil.unit_ded: F′ X = 1 + ℓ^N Y), and let t^r not be a multiple of ℓ
  for r < e (lang/TPowNot.pow_not). Then for every q and s
      t^(e q + r) = ℓ^(q+1+s) a   is impossible                                                    (val_bound)
  by induction on q: one factor t^e = ℓ F′ is cancelled against ℓ (lang/ScalarQ.l_nzd) and F′ is inverted modulo
  ℓ^(q+1). That is, t^c ∈ ℓ^M R forces c ≥ e M.
    pw_add, pw_mul_cancel, val_step, val_core, val_bound
  Lean 4 core plus lang/TPowNot; proofs by hand (lib_ring), no axioms.
-/
import lang.TPowNot
import lib.RingTac

namespace TVal

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open MonicD (MonicD)

section
variable {S : Type} (K : CRing S)

theorem pw_add (a : S) (k : Nat) : ∀ n : Nat, pw K a (k + n) = K.mul (pw K a k) (pw K a n)
  | 0 => by
    show pw K a k = K.mul (pw K a k) K.one
    lib_ring
  | n + 1 => by
    show K.mul (pw K a (k + n)) a = K.mul (pw K a k) (K.mul (pw K a n) a)
    rw [pw_add a k n]
    lib_ring

end

/-- ℓ x = ℓ y gives x = y in the layer. -/
theorem pw_mul_cancel (g : List Int) (l' : Nat) (x y : QT intR intZT g)
    (h : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) x
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) y) : x = y := by
  have h0 : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2)))
      ((qRing intR intZT g).add x ((qRing intR intZT g).neg y)) = (qRing intR intZT g).zero := by
    have e : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2)))
        ((qRing intR intZT g).add x ((qRing intR intZT g).neg y))
        = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) x)
          ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) y)) := by
      lib_ring
    rw [e, h]
    lib_ring
  have h1 := ScalarQ.l_nzd g l' _ h0
  have e2 : x = (qRing intR intZT g).add ((qRing intR intZT g).add x ((qRing intR intZT g).neg y)) y := by lib_ring
  rw [e2, h1]
  lib_ring

/-- **one step**: from t^(c+e) = ℓ^(q+2) a, t^e = ℓ F′ and F′ X = 1 + ℓ^(q+1) Y follows t^c = ℓ^(q+1) a′. -/
theorem val_step (g : List Int) (l' : Nat) (t F' X Y a : QT intR intZT g) (c e q : Nat)
    (hte : pw (qRing intR intZT g) t e = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) F')
    (hX : (qRing intR intZT g).mul F' X
      = (qRing intR intZT g).add (qRing intR intZT g).one
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1)) Y))
    (h : pw (qRing intR intZT g) t (c + e)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1 + 1)) a) :
    pw (qRing intR intZT g) t c
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1))
          ((qRing intR intZT g).add ((qRing intR intZT g).mul a X)
            ((qRing intR intZT g).neg ((qRing intR intZT g).mul (pw (qRing intR intZT g) t c) Y))) := by
  rw [pw_add (qRing intR intZT g) t c e, hte] at h
  have h2 : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2)))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) t c) F')
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2)))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1)) a) := by
    have e1 : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2)))
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) t c) F')
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) t c)
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) F') := by lib_ring
    have e2 : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2)))
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1)) a)
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1 + 1)) a := by
      show _ = (qRing intR intZT g).mul ((qRing intR intZT g).mul
        (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1))
        ((iota intR intZT g).f (Int.ofNat (l' + 2)))) a
      lib_ring
    rw [e1, e2, h]
  have h3 := pw_mul_cancel g l' _ _ h2
  have e3 : pw (qRing intR intZT g) t c
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((qRing intR intZT g).mul (pw (qRing intR intZT g) t c) F') X)
        ((qRing intR intZT g).neg ((qRing intR intZT g).mul (pw (qRing intR intZT g) t c)
          ((qRing intR intZT g).add ((qRing intR intZT g).mul F' X)
            ((qRing intR intZT g).neg (qRing intR intZT g).one)))) := by lib_ring
  conv => lhs; rw [e3]
  rw [h3, hX]
  lib_ring

/-- the bound at exponent e q + r with exactly q + 1 factors ℓ. -/
theorem val_core (g : List Int) (l' : Nat) (φ : List Int) (f : Nat) (hφ : MonicD intR φ f) (e r : Nat)
    (hr : r * f + 1 ≤ g.length) (F' : QT intR intZT g)
    (hte : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) e
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) F')
    (hU : ∀ N : Nat, Exists fun X : QT intR intZT g => Exists fun Y : QT intR intZT g =>
      (qRing intR intZT g).mul F' X = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) Y)) :
    ∀ (q : Nat) (a : QT intR intZT g), pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) (e * q + r)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1)) a → False
  | 0, a, h => by
    rw [Nat.mul_zero, Nat.zero_add] at h
    apply TPowNot.pow_not g l' φ f hφ r hr a
    rw [h]
    show (qRing intR intZT g).mul ((qRing intR intZT g).mul (qRing intR intZT g).one
      ((iota intR intZT g).f (Int.ofNat (l' + 2)))) a = _
    lib_ring
  | q + 1, a, h => by
    obtain ⟨X, Y, hX⟩ := hU (q + 1)
    have he : e * (q + 1) + r = (e * q + r) + e := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [he] at h
    exact val_core g l' φ f hφ e r hr F' hte hU q _
      (val_step g l' _ F' X Y a (e * q + r) e q hte hX h)

/-- **the valuation bound**: t^(e q + r) = ℓ^(q+1+s) a is impossible for r < e (r f < deg G). -/
theorem val_bound (g : List Int) (l' : Nat) (φ : List Int) (f : Nat) (hφ : MonicD intR φ f) (e r : Nat)
    (hr : r * f + 1 ≤ g.length) (F' : QT intR intZT g)
    (hte : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) e
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) F')
    (hU : ∀ N : Nat, Exists fun X : QT intR intZT g => Exists fun Y : QT intR intZT g =>
      (qRing intR intZT g).mul F' X = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) Y))
    (q s : Nat) (a : QT intR intZT g)
    (h : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) (e * q + r)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1 + s)) a) :
    False := by
  rw [pw_add (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (q + 1) s] at h
  apply val_core g l' φ f hφ e r hr F' hte hU q
    ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) s) a)
  rw [h]
  lib_ring

end TVal

#print axioms TVal.pw_add
#print axioms TVal.pw_mul_cancel
#print axioms TVal.val_step
#print axioms TVal.val_core
#print axioms TVal.val_bound
