/-
  lang/CMReciprocity — T43, cycle 205: reciprocity for the two CM elliptic curves over ℚ, Hecke side ⇄ point counts.

  For a finite field F of the interface with characteristic p, ker(ℤ → F) = pℤ and |F| = p^(N+1):
    cm_gauss_split   y² = x³ − x, p ≡ 1 (4), π = c + di any primary of norm p:   a(F) = s_{N+1}(ψ(π) + ψ(π̄), p) = s_{N+1}(2c, p)
    cm_gauss_inert   y² = x³ − x, p ≡ 3 (4):                                       a(F) = s_{N+1}(0, p)
    cm_eisen_split   y² = x³ + 1, p ≡ 1 (6), π = x + y√−3 (x ≡ 1 mod 3) of norm p:   a(F) = s_{N+1}(2x, p)
    cm_eisen_inert   y² = x³ + 1, p ≡ 5 (6):                                       a(F) = s_{N+1}(0, p)
  s_n(A, P) = α^n + β^n with α + β = A, αβ = P: the Frobenius traces of E over every such F are the Hecke eigenvalues of θ_ψ
  (ThetaCoef) — statement (A) for these two CM forms, at every prime p > 3 and every finite field of characteristic p.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ZetaAll3
import lang.GaussAp
import lang.EisenAp

namespace CMReciprocity

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor ZetaAll
open LibRing (castZ castN)

theorem bridge (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun x => FinField.chi (FinField.ffp m hpr) (FinSign.f (FinField.ffp m hpr) x)) (FinField.ffp m hpr).els
      = sumK LibInt.intR (fun x => QChar.chi m (CMInert.cub (ring (2 * m + 1 + 1)) x)) (ConicSum.L m) := rfl

variable {R : Type} [DecidableEq R]

theorem cm_gauss_split (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1)
    (c d : Int) (hP : Primary ⟨c, d⟩) (hcd : c * c + d * d = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1))
    (F : FinField.FF R) (hchar : nsm F.K (2 * (2 * j + 1) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1)) (N + 1))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) :
    -sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els = s (2 * c) (Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1)) (N + 1) := by
  rw [zeta_all (2 * j + 1) hpr F hchar hcast N hq key hkey, ← bridge (2 * j + 1) hpr, GaussAp.gauss_ap4 j hpr c d hP hcd]

theorem cm_gauss_inert (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j) + 1 + 1 + 1)
    (F : FinField.FF R) (hchar : nsm F.K (2 * (2 * j) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (N + 1))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) :
    -sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els = s 0 (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (N + 1) := by
  rw [zeta_all (2 * j) hpr F hchar hcast N hq key hkey, InertFq.s1_inert j hpr]; rfl

theorem cm_eisen_split (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (3 * t + 2) + 1 + 1 + 1)
    (x y : Int) (hxy : x * x + 3 * (y * y) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (hx : ∃ s, x = 3 * s + 1)
    (F : FinField.FF R) (hchar : nsm F.K (2 * (3 * t + 2) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (N + 1)) :
    -FinCubic.psi F F.K.one = s (2 * x) (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (N + 1) := by
  have h3 := EisenAp.p_ne_three (3 * t + 2) (2 * t + 2) (by lib_nat)
  rw [ZetaAll3.zeta_all3 (3 * t + 2) hpr h3 F hchar hcast N hq,
    EisenAp.eisen_ap (3 * t + 2) hpr (2 * t + 2) (by lib_nat) x y hxy hx, show -(-2 * x) = 2 * x by lib_int]

theorem cm_eisen_inert (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (3 * t + 1) + 1 + 1 + 1)
    (F : FinField.FF R) (hchar : nsm F.K (2 * (3 * t + 1) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (N + 1)) :
    -FinCubic.psi F F.K.one = s 0 (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (N + 1) := by
  have h3 : 2 * (3 * t + 1) + 1 + 1 + 1 ≠ 3 := fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show 2 * (3 * t + 1) + 1 + 1 + 1 = (6 * t + 1) + 1 + 1 + 1 + 1 by lib_nat).symm.trans e))))
  rw [ZetaAll3.zeta_all3 (3 * t + 1) hpr h3 F hchar hcast N hq, ZetaAll3.psi_p_inert t hpr]; rfl

end CMReciprocity

#print axioms CMReciprocity.bridge
#print axioms CMReciprocity.cm_gauss_split
#print axioms CMReciprocity.cm_gauss_inert
#print axioms CMReciprocity.cm_eisen_split
#print axioms CMReciprocity.cm_eisen_inert
