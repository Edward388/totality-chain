/-
  lib/HeckeHom.lean — T46 shared library (G1506, agent1 T51 / 11a): ring homomorphisms commute with Hecke operators.

    IsHom K L φ    φ preserves 0, 1, +, ·
    hom_castN      φ (castN n) = castN n
    hom_hk         φ (T_p a)(n) = T_p(φ ∘ a)(n) with factor φ(c)
    eig_hom        a T_p-eigen in K ⇒ φ ∘ a T_p-eigen in L (eigenvalue φ(λ), factor φ(c))
    castZ_hom      castZ : ℤ → K is a homomorphism (from LibInt.intR)
    cong_eis       a over K normalized; p ≠ q: T_p a = a(p)·a with factor p; U_q a = a(q)·a; φ : K → L a homomorphism with
                   φ(a(p)) = 1 + p (p ≠ q) and φ(a(q)) = 1  ⇒  φ(a(n)) = Σ_{d ∣ n, q ∤ d} d in L for all n > 0
                   (e.g. K = ℤ, L = ℤ/5, q = 11: the Eisenstein congruence of 11a from the prime data)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EisLevel
import lib.CastZ
import lib.IntRing

namespace LibHeckeHom
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibPrimePow

variable {R S : Type} (K : CRing R) (L : CRing S)

def IsHom (φ : R → S) : Prop :=
  φ K.zero = L.zero ∧ φ K.one = L.one ∧ (∀ x y, φ (K.add x y) = L.add (φ x) (φ y)) ∧ (∀ x y, φ (K.mul x y) = L.mul (φ x) (φ y))

theorem hom_castN (φ : R → S) (h : IsHom K L φ) : ∀ n, φ (castN K n) = castN L n
  | 0 => h.1
  | n + 1 => by
    show φ (K.add K.one (castN K n)) = L.add L.one (castN L n)
    rw [h.2.2.1, h.2.1, hom_castN φ h n]

theorem hom_hk (φ : R → S) (h : IsHom K L φ) (p : Nat) (c : R) (a : Nat → R) (n : Nat) :
    φ (hk K p c a n) = hk L p (φ c) (fun i => φ (a i)) n := by
  unfold hk
  rw [h.2.2.1]
  cases Nat.beq (md p n) 0
  · exact congrArg (L.add (φ (a (p * n)))) h.1
  · exact congrArg (L.add (φ (a (p * n)))) (h.2.2.2 c (a (dv p n)))

theorem eig_hom (φ : R → S) (h : IsHom K L φ) (p : Nat) (c l : R) (a : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (n : Nat) :
    hk L p (φ c) (fun i => φ (a i)) n = L.mul (φ l) (φ (a n)) := by
  rw [← hom_hk K L φ h, heig, h.2.2.2]

theorem castZ_hom : IsHom LibInt.intR K (castZ K) :=
  ⟨rfl, by show K.add K.one K.zero = K.one; lib_ring, fun x y => LibCastZ.castZ_add K x y,
    fun x y => LibCastZ.castZ_mul K x y⟩

theorem cong_eis (φ : R → S) (h : IsHom K L φ) {q : Nat} (hq : Prime q) (a : Nat → R)
    (hgood : ∀ p, Prime p → p ≠ q → ∀ n, hk K p (castN K p) a n = K.mul (a p) (a n))
    (hbad : ∀ n, up q a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hcong : ∀ p, Prime p → p ≠ q → φ (a p) = L.add L.one (castN L p)) (hq1 : φ (a q) = L.one)
    {n : Nat} (hn : 0 < n) : φ (a n) = LibEisLevel.s L q n :=
  LibEisLevel.eis_unique L hq (fun i => φ (a i))
    (fun p hp hpq k => by
      have e := eig_hom K L φ h p (castN K p) (a p) a (hgood p hp hpq) k
      rw [hom_castN K L φ h, hcong p hp hpq] at e
      exact e)
    (fun k => by
      show φ (up q a k) = φ (a k)
      rw [hbad k, h.2.2.2, hq1]
      generalize φ (a k) = z; lib_ring)
    (by show φ (a 1) = L.one; rw [h1, h.2.1]) hn

end LibHeckeHom

#print axioms LibHeckeHom.hom_castN
#print axioms LibHeckeHom.hom_hk
#print axioms LibHeckeHom.eig_hom
#print axioms LibHeckeHom.castZ_hom
#print axioms LibHeckeHom.cong_eis
