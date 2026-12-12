/-
  lang/FrobHom — the Frobenius x ↦ x^ℓ as a ring map in characteristic ℓ, its iterates, and products of linear
  factors (LGL P2d-0, T4, Tr23c-2a: unramified levels are Galois). For a prime ℓ = j + 2 and a ring L with
  ℓ · 1 = 0:
      frobH        x ↦ x^ℓ is a ring map L → L                                     (Frobenius.frob_add, pw_mul)
      frob_inj     with no zero divisors it is injective
      fi, fi_inj, fi_comp     the iterates x ↦ x^(ℓ^k), injective, fi (s + a) = fi a ∘ fi s
      char_of      a ring map ℤ/ℓ → L gives ℓ · 1 = 0 in L
      fi_const     the iterates fix the image of ℤ/ℓ (Fermat)
      prodLin_app, prodLin_rot   ∏ over rs ++ ts is the product; ∏ over rs ++ [r] equals ∏ over r :: rs
  Lean 4 core plus lang/FixFp; proofs by hand (lib_ring), no axioms.
-/
import lang.FixFp

namespace FrobHom

open DetChain
open Frobenius (pw nsm)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest polRing)
open SplitField (prodLin)

section ring
variable {T : Type} (L : CRing T) (j : Nat)

theorem pw_zero : ∀ n, pw L L.zero (n + 1) = L.zero
  | 0 => by
    show L.mul L.one L.zero = L.zero
    lib_ring
  | n + 1 => by
    show L.mul (pw L L.zero (n + 1)) L.zero = L.zero
    lib_ring

theorem pw_one : ∀ n, pw L L.one n = L.one
  | 0 => rfl
  | n + 1 => by
    show L.mul (pw L L.one n) L.one = L.one
    rw [pw_one n]
    lib_ring

theorem pw_neg (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm L (j + 1 + 1) L.one = L.zero) (a : T) :
    pw L (L.neg a) (j + 1 + 1) = L.neg (pw L a (j + 1 + 1)) := by
  have e := Frobenius.frob_add L j hpr hp (L.neg a) a
  rw [(by lib_ring : L.add (L.neg a) a = L.zero), pw_zero L (j + 1)] at e
  have e2 : pw L (L.neg a) (j + 1 + 1)
      = L.add (L.add (pw L (L.neg a) (j + 1 + 1)) (pw L a (j + 1 + 1))) (L.neg (pw L a (j + 1 + 1))) := by lib_ring
  rw [e2, ← e]
  lib_ring

/-- **the Frobenius ring map** x ↦ x^ℓ. -/
def frobH (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm L (j + 1 + 1) L.one = L.zero) : RHom L L where
  f x := pw L x (j + 1 + 1)
  add a b := Frobenius.frob_add L j hpr hp a b
  mul a b := Frobenius.pw_mul L a b (j + 1 + 1)
  neg a := pw_neg L j hpr hp a
  zero := pw_zero L (j + 1)
  one := pw_one L (j + 1 + 1)

theorem pw_eq_zero (hL : NoZD L) (x : T) : ∀ n, pw L x (n + 1) = L.zero → x = L.zero
  | 0, h => by
    have e : x = L.mul L.one x := by lib_ring
    rw [e]
    exact h
  | n + 1, h => by
    cases hL _ _ h with
    | inl h1 => exact pw_eq_zero hL x n h1
    | inr h2 => exact h2

/-- **the Frobenius is injective** without zero divisors. -/
theorem frob_inj (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm L (j + 1 + 1) L.one = L.zero) (hL : NoZD L) (a b : T)
    (h : pw L a (j + 1 + 1) = pw L b (j + 1 + 1)) : a = b := by
  have h0 : pw L (L.add a (L.neg b)) (j + 1 + 1) = L.zero := by
    rw [Frobenius.frob_add L j hpr hp, pw_neg L j hpr hp, h]
    lib_ring
  have hz := pw_eq_zero L hL _ (j + 1) h0
  have e : a = L.add (L.add a (L.neg b)) b := by lib_ring
  rw [e, hz]
  lib_ring

/-- the iterates x ↦ x^(ℓ^k). -/
def fi : Nat → T → T
  | 0, x => x
  | k + 1, x => pw L (fi k x) (j + 1 + 1)

theorem fi_inj (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm L (j + 1 + 1) L.one = L.zero) (hL : NoZD L) (a b : T) : ∀ k, fi L j k a = fi L j k b → a = b
  | 0, h => h
  | k + 1, h => fi_inj hpr hp hL a b k (frob_inj L j hpr hp hL _ _ h)

theorem fi_comp (s : Nat) (x : T) : ∀ a, fi L j (s + a) x = fi L j a (fi L j s x)
  | 0 => rfl
  | a + 1 => by
    show pw L (fi L j (s + a) x) (j + 1 + 1) = pw L (fi L j a (fi L j s x)) (j + 1 + 1)
    rw [fi_comp s x a]

theorem nsm_map {S : Type} (K : CRing S) (φ : RHom K L) (x : S) : ∀ n, φ.f (nsm K n x) = nsm L n (φ.f x)
  | 0 => φ.zero
  | n + 1 => by
    show φ.f (K.add (nsm K n x) x) = L.add (nsm L n (φ.f x)) (φ.f x)
    rw [φ.add, nsm_map K φ x n]

/-- a ring map ℤ/ℓ → L gives ℓ · 1 = 0 in L. -/
theorem char_of (φ : RHom (ZMod.ring (j + 1)) L) : nsm L (j + 1 + 1) L.one = L.zero := by
  rw [← φ.one, ← nsm_map L _ φ, ZMod.char_p]
  exact φ.zero

/-- the iterates fix the image of ℤ/ℓ. -/
theorem fi_const (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (φ : RHom (ZMod.ring (j + 1)) L) (c : ZMod.Zp (j + 1)) : ∀ k, fi L j k (φ.f c) = φ.f c
  | 0 => rfl
  | k + 1 => by
    show pw L (fi L j k (φ.f c)) (j + 1 + 1) = φ.f c
    rw [fi_const hpr φ c k, ← FixFp.pw_map L j φ, ZMod.fermat j hpr]

end ring

section prod
variable {T : Type} (L : CRing T) (Z : ZTest L)

theorem prodLin_app : ∀ rs ts : List T,
    prodLin L Z (rs ++ ts) = (polRing L Z).mul (prodLin L Z rs) (prodLin L Z ts)
  | [], ts => by
    show prodLin L Z ts = (polRing L Z).mul (polRing L Z).one (prodLin L Z ts)
    lib_ring
  | r :: rs, ts => by
    show (polRing L Z).mul (Found.Mot60.mk L Z [L.neg r, L.one]) (prodLin L Z (rs ++ ts))
      = (polRing L Z).mul ((polRing L Z).mul (Found.Mot60.mk L Z [L.neg r, L.one]) (prodLin L Z rs)) (prodLin L Z ts)
    rw [prodLin_app rs ts]
    lib_ring

/-- **rotation**: ∏ over rs ++ [r] equals ∏ over r :: rs. -/
theorem prodLin_rot (r : T) (rs : List T) : prodLin L Z (rs ++ [r]) = prodLin L Z (r :: rs) := by
  rw [prodLin_app]
  show (polRing L Z).mul (prodLin L Z rs)
      ((polRing L Z).mul (Found.Mot60.mk L Z [L.neg r, L.one]) (polRing L Z).one)
    = (polRing L Z).mul (Found.Mot60.mk L Z [L.neg r, L.one]) (prodLin L Z rs)
  lib_ring

end prod

end FrobHom

#print axioms FrobHom.pw_zero
#print axioms FrobHom.pw_one
#print axioms FrobHom.pw_neg
#print axioms FrobHom.frobH
#print axioms FrobHom.pw_eq_zero
#print axioms FrobHom.frob_inj
#print axioms FrobHom.fi
#print axioms FrobHom.fi_inj
#print axioms FrobHom.fi_comp
#print axioms FrobHom.nsm_map
#print axioms FrobHom.char_of
#print axioms FrobHom.fi_const
#print axioms FrobHom.prodLin_app
#print axioms FrobHom.prodLin_rot
