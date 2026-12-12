/-
  lang/FrobDiv — h̄ divides X^(ℓ^(d m)) − X over 𝔽_ℓ (LGL P2d-0, T4, Tr23d-3a: the embedding step of the
  unramified tower). For an irreducible monic h̄ = h ++ [1] of degree d over ℤ/ℓ and every m,
      X^(ℓ^(d m)) − X = Q · h̄   in (ℤ/ℓ)[X]   for some Q.                                       (frob_div)
  Evaluation at θ in K[y]/(h̄) is reduction mod h̄ (AdjRootZ.ev_class), θ^(ℓ^d) = θ (FrobPeriod.fi_period), so the
  class of X^(ℓ^(d m)) − X is 0; a polynomial with class 0 is a multiple of h̄ (ker_div, from PolQuotZ.red_spec).
    ker_div, ev_rep_map, qred_pw, pw_add', pw_pw', fi_pw, fi_mul, frob_div
  Lean 4 core plus lang/FpFermat; proofs by hand (lib_ring), no axioms.
-/
import lang.FpFermat

namespace FrobDiv

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open AdjRootZ (iota theta)
open PolQuotZ (QT qRing qred Gm)
open FrobHom (fi)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- **a polynomial with class 0 is a multiple of h ++ [1]**. -/
theorem ker_div (x : PolT K Z) (hx : qred K Z h x = (qRing K Z h).zero) :
    x = (polRing K Z).mul (mk K Z (MonicDiv.divM K h x.1).1) (Gm K Z h) := by
  have e := PolQuotZ.red_spec K Z h x
  have r0 : PolQuotZ.red K Z h x = (polRing K Z).zero :=
    (congrArg Subtype.val hx).trans (PolQuotZ.red_short K Z h (polRing K Z).zero (Nat.zero_le _))
  rw [r0] at e
  exact e.trans (by lib_ring)

/-- X^k with coefficients mapped by a ring map evaluates to x^k. -/
theorem ev_rep_map {S : Type} (L : CRing S) (φ : RHom K L) (x : S) :
    ∀ k, ev L ((List.replicate k K.zero ++ [K.one]).map φ.f) x = Frobenius.pw L x k
  | 0 => by
    show L.add (φ.f K.one) (L.mul x L.zero) = L.one
    rw [φ.one]
    lib_ring
  | k + 1 => by
    show L.add (φ.f K.zero) (L.mul x (ev L ((List.replicate k K.zero ++ [K.one]).map φ.f) x)) = L.mul (Frobenius.pw L x k) x
    rw [φ.zero, ev_rep_map L φ x k]
    lib_ring

/-- the class of X^k is θ^k. -/
theorem qred_pw (k : Nat) :
    qred K Z h (mk K Z (List.replicate k K.zero ++ [K.one])) = Frobenius.pw (qRing K Z h) (theta K Z h) k :=
  (AdjRootZ.ev_class K Z h _).symm.trans (ev_rep_map K (qRing K Z h) (iota K Z h) (theta K Z h) k)

end

section
variable {T : Type} (L : CRing T)

theorem pw_add' (x : T) (a : Nat) : ∀ b, Frobenius.pw L x (a + b) = L.mul (Frobenius.pw L x a) (Frobenius.pw L x b)
  | 0 => by
    show Frobenius.pw L x a = L.mul (Frobenius.pw L x a) L.one
    lib_ring
  | b + 1 => by
    show L.mul (Frobenius.pw L x (a + b)) x = L.mul (Frobenius.pw L x a) (L.mul (Frobenius.pw L x b) x)
    rw [pw_add' x a b]
    lib_ring

theorem pw_pw' (x : T) (a : Nat) : ∀ b, Frobenius.pw L (Frobenius.pw L x a) b = Frobenius.pw L x (a * b)
  | 0 => rfl
  | b + 1 => by
    show L.mul (Frobenius.pw L (Frobenius.pw L x a) b) (Frobenius.pw L x a) = Frobenius.pw L x (a * b + a)
    rw [pw_pw' x a b, pw_add']

/-- the Frobenius iterates are powers: fi k x = x^(ℓ^k). -/
theorem fi_pw (j : Nat) (x : T) : ∀ k, fi L j k x = Frobenius.pw L x ((j + 1 + 1) ^ k)
  | 0 => by
    show x = L.mul L.one x
    lib_ring
  | k + 1 => by
    show Frobenius.pw L (fi L j k x) (j + 1 + 1) = Frobenius.pw L x ((j + 1 + 1) ^ k * (j + 1 + 1))
    rw [fi_pw j x k, pw_pw']

/-- a period d of fi is a period d m. -/
theorem fi_mul (j d : Nat) (x : T) (hx : fi L j d x = x) : ∀ m, fi L j (d * m) x = x
  | 0 => rfl
  | m + 1 => by
    show fi L j (d * m + d) x = x
    rw [FrobHom.fi_comp L j (d * m) x d, fi_mul j d x hx m, hx]

end

/-- **h̄ divides X^(ℓ^(d m)) − X over 𝔽_ℓ** (h̄ = (h0 :: hs) ++ [1] irreducible, d = |hs| + 1). -/
theorem frob_div (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (m : Nat) : Exists fun Q : PolT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) =>
      (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).add
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
          (List.replicate ((j + 1 + 1) ^ ((hs.length + 1) * m)) (ZMod.ring (j + 1)).zero ++ [(ZMod.ring (j + 1)).one]))
        ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).neg
          (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) [(ZMod.ring (j + 1)).zero, (ZMod.ring (j + 1)).one]))
      = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul Q
          (Gm (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) := by
  have hp := fi_mul (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1)
    (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (FrobPeriod.fi_period j hpr h0 hs hirr) m
  rw [fi_pw] at hp
  refine Exists.intro _ (ker_div (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) _ ?_)
  rw [AdjRootZ.qred_add, AdjRootZ.qred_neg, qred_pw, hp]
  show (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).add
      (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
      ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).neg
        (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) = _
  lib_ring

end FrobDiv

#print axioms FrobDiv.ker_div
#print axioms FrobDiv.ev_rep_map
#print axioms FrobDiv.qred_pw
#print axioms FrobDiv.pw_add'
#print axioms FrobDiv.pw_pw'
#print axioms FrobDiv.fi_pw
#print axioms FrobDiv.fi_mul
#print axioms FrobDiv.frob_div
