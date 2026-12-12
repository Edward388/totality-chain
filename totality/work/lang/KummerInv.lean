/-
  lang/KummerInv — T49 (Kummer step): **inverses in K[x]/(x^n − c) through the norm**. With Φ the Frobenius
  (lang/TwistIter) of period n: N(y) = Π_{k<n} Φ^k(y) is Φ-fixed, hence a constant N(y)(0)·1 (lang/TwistFix);
  for y ≠ 0 every Φ^k(y) ≠ 0, so N(y) ≠ 0 when the ring has no zero divisors (lang/KummerNoZD), and
  y^(-1) = (N(y)(0)^(-1)·1)·Π_{0<k<n} Φ^k(y).
    nrm, cof, nrm_eq, nrm_fix, it_ne_zero, prodI_ne, nrm_const, inv, inv_spec
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.KummerNoZD

namespace KummerInv

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter TwistCoef
  TwistS TwistBeta TwistFix IdemAtom1 IdemAtom2 KummerNoZD

variable {R : Type} (K : CRing R) (j' : Nat) (c : R) (t : Nat)

def nrm (y : V R (j' + 1 + 1)) : V R (j' + 1 + 1) := prodI (tring (j' + 1) K c) (Phi K (j' + 1) c t) y (j' + 1 + 1)

def cof (y : V R (j' + 1 + 1)) : V R (j' + 1 + 1) := prodQ (tring (j' + 1) K c) (Phi K (j' + 1) c t) y (j' + 1)

theorem nrm_eq (y : V R (j' + 1 + 1)) : nrm K j' c t y = (tring (j' + 1) K c).mul y (cof K j' c t y) :=
  prod_succ (tring (j' + 1) K c) (Phi K (j' + 1) c t) y (j' + 1)

theorem nrm_fix (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a) (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one)
    (y : V R (j' + 1 + 1)) : Phi K (j' + 1) c t (nrm K j' c t y) = nrm K j' c t y := by
  unfold nrm
  rw [phi_prod (tring (j' + 1) K c) (Phi K (j' + 1) c t) (endo K (j' + 1) c t j e hpr hp hQ)]
  show (tring (j' + 1) K c).mul (prodQ (tring (j' + 1) K c) (Phi K (j' + 1) c t) y (j' + 1))
      (it (Phi K (j' + 1) c t) (j' + 1 + 1) y) = _
  rw [it_eq, phiN_r K c t j' j e hpr hp hQ hferm hwr, (tring (j' + 1) K c).mul_comm, ← prod_succ]

theorem it_ne_zero (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a) (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one)
    (y : V R (j' + 1 + 1)) (hy : y ≠ (tring (j' + 1) K c).zero) (k : Nat) (hk : k ≤ j' + 1 + 1) :
    it (Phi K (j' + 1) c t) k y ≠ (tring (j' + 1) K c).zero := fun h => hy (by
  match Nat.le.dest hk with
  | ⟨d, hd⟩ =>
    have e1 : it (Phi K (j' + 1) c t) (k + d) y = y := by
      rw [hd, it_eq]
      exact phiN_r K c t j' j e hpr hp hQ hferm hwr y
    rw [← e1, it_comp, h, it_zero (tring (j' + 1) K c) (Phi K (j' + 1) c t) (endo K (j' + 1) c t j e hpr hp hQ)])

theorem prodI_ne (hE : NoZD (tring (j' + 1) K c)) (h10 : (tring (j' + 1) K c).one ≠ (tring (j' + 1) K c).zero)
    (y : V R (j' + 1 + 1)) (hit : ∀ k, k ≤ j' + 1 + 1 → it (Phi K (j' + 1) c t) k y ≠ (tring (j' + 1) K c).zero) :
    ∀ k, k ≤ j' + 1 + 1 → prodI (tring (j' + 1) K c) (Phi K (j' + 1) c t) y k ≠ (tring (j' + 1) K c).zero
  | 0, _ => h10
  | k + 1, hk => fun h => by
    rcases hE _ _ h with h1 | h1
    · exact prodI_ne hE h10 y hit k (Nat.le_of_succ_le hk) h1
    · exact hit k (Nat.le_of_succ_le hk) h1

/-- The inverse, given an inverse map on K. -/
def inv (ivK : R → R) (y : V R (j' + 1 + 1)) : V R (j' + 1 + 1) :=
  (tring (j' + 1) K c).mul
    (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (ivK (gt K (j' + 1) (nrm K j' c t y) (ring (j' + 1)).zero)))
    (cof K j' c t y)

/-- **y^(-1)·y = 1.** -/
theorem inv_spec [DecidableEq R] (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (ivK : R → R) (hivK : ∀ x, x ≠ K.zero → K.mul (ivK x) x = K.one)
    (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one)
    (y : V R (j' + 1 + 1)) (hy : y ≠ (tring (j' + 1) K c).zero) :
    (tring (j' + 1) K c).mul (inv K j' c t ivK y) y = (tring (j' + 1) K c).one := by
  have hE := nozd K c t j' hK h10 hinv j e hpr hp hQ hferm hr hwr hw1
  have hN := fix_const K j' c t hK j e hpr hp hQ hferm hr hwr hw1 (nrm K j' c t y) (nrm_fix K j' c t j e hpr hp hQ hferm hwr y)
  obtain ⟨s, hs⟩ : ∃ s, s = gt K (j' + 1) (nrm K j' c t y) (ring (j' + 1)).zero := ⟨_, rfl⟩
  have hN0 : nrm K j' c t y ≠ (tring (j' + 1) K c).zero :=
    prodI_ne K j' c t hE (one_ne K (j' + 1) c h10) y
      (fun k hk => it_ne_zero K j' c t j e hpr hp hQ hferm hwr y hy k hk) (j' + 1 + 1) (Nat.le_refl _)
  have hs0 : s ≠ K.zero := fun h => hN0 (by rw [hN, ← hs, h]; exact mono0_zero K j' c)
  unfold inv
  rw [← hs, (tring (j' + 1) K c).mul_assoc, (tring (j' + 1) K c).mul_comm (cof K j' c t y), ← nrm_eq, hN, ← hs]
  show tmul (j' + 1) K c (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero (ivK s))
    (GroupRingFrob.mono K (j' + 1) (ring (j' + 1)).zero s) = _
  rw [mono0_mul, hivK s hs0]
  exact (one_eq K (j' + 1) c).symm

end KummerInv

#print axioms KummerInv.nrm
#print axioms KummerInv.cof
#print axioms KummerInv.nrm_eq
#print axioms KummerInv.nrm_fix
#print axioms KummerInv.it_ne_zero
#print axioms KummerInv.prodI_ne
#print axioms KummerInv.inv
#print axioms KummerInv.inv_spec
