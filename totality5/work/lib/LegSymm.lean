/-
  lib/LegSymm.lean — T46 shared library, cycle 235: the λ ↦ 1 − λ symmetry of the Legendre family.

  finite field data (LibFFSum), q − 1 = n + 1 = 2h,  Hv(λ) = Σ_{i ≤ h} C(h,i)² λ^i:
    sum_refl        Σ_x f(1 − x) = Σ_x f(x)
    legF_refl       x ↦ 1 − x:  f_λ(1 − x) = −f_{1−λ}(x)
    leg_refl        Σ_x f_λ(x)^h = (−1)^h Σ_x f_{1−λ}(x)^h
    hasse_refl      Hv(λ) = (−1)^h Hv(1 − λ)
    hasse_half      2λ = 1, 2 ≠ 0, h odd ⇒ Hv(λ) = 0             (y² = x(x−1)(x−1/2) is supersingular for q ≡ 3 mod 4)
  Lean 4 core only, no axioms.
-/
import lib.LegHasseCM

namespace LibLegSymm
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegHasse

section
variable {R : Type} (K : CRing R)

theorem legF_refl (lam x : R) : legF K lam (sub K K.one x) = K.neg (legF K (sub K K.one lam) x) := by
  unfold legF sub; lib_ring

theorem pw_neg (y : R) (h : Nat) : pw K (K.neg y) h = K.mul (pw K (K.neg K.one) h) (pw K y h) := by
  rw [show K.neg y = K.mul (K.neg K.one) y by lib_ring, LibCentralBinom2.pw_mul]

def Hv (h : Nat) (lam : R) : R :=
  sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K lam i)) (rng (h + 1))

theorem neg_one_sq (h : Nat) : K.mul (pw K (K.neg K.one) h) (pw K (K.neg K.one) h) = K.one := by
  rw [← LibCentralBinom2.pw_mul, show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, LibFermat.pw_one]
end

section FF
variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hd hall in
theorem sum_refl (f : R → R) : sum (toSemi K) (fun x => f (sub K K.one x)) els = sum (toSemi K) f els :=
  reindex_bij (toSemi K) els (fun z => onehot_dist_K K z els hd (hall z)) (fun x => sub K K.one x) (fun x => sub K K.one x)
    (fun x => by unfold sub; lib_ring) (fun x => by unfold sub; lib_ring) f

include hd hall in
theorem leg_refl (lam : R) (h : Nat) :
    sum (toSemi K) (fun x => pw K (legF K lam x) h) els
      = K.mul (pw K (K.neg K.one) h) (sum (toSemi K) (fun x => pw K (legF K (sub K K.one lam) x) h) els) := by
  rw [← sum_refl K els hd hall (fun x => pw K (legF K lam x) h)]
  rw [mulS]
  apply sum_ext (toSemi K); intro x
  show pw K (legF K lam (sub K K.one x)) h = _
  rw [legF_refl, pw_neg]

include hK h10 hd hall hlen hfer hq in
/-- **Hv(λ) = (−1)^h Hv(1 − λ).** -/
theorem hasse_refl (h : Nat) (hn : n + 1 = 2 * h) (lam : R) :
    Hv K h lam = K.mul (pw K (K.neg K.one) h) (Hv K h (sub K K.one lam)) := by
  have e := leg_refl K els hd hall lam h
  rw [leg_hasse K hK h10 els hd hall n hlen hfer hq h hn, leg_hasse K hK h10 els hd hall n hlen hfer hq h hn] at e
  -- e : −(s·H λ) = s·(−(s·H(1−λ))),  s = (−1)^h, s² = 1
  have e2 := congrArg (fun y => K.neg (K.mul (pw K (K.neg K.one) h) y)) e
  have s2 := neg_one_sq K h
  unfold Hv
  generalize pw K (K.neg K.one) h = s at e2 s2 ⊢
  generalize sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K lam i)) (rng (h + 1)) = A at e2 ⊢
  generalize sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K (sub K K.one lam) i)) (rng (h + 1)) = B at e2 ⊢
  have l : K.neg (K.mul s (K.neg (K.mul s A))) = K.mul (K.mul s s) A := by lib_ring
  have r : K.neg (K.mul s (K.mul s (K.neg (K.mul s B)))) = K.mul (K.mul s s) (K.mul s B) := by lib_ring
  rw [l, r, s2] at e2
  rw [← K.one_mul A, e2, K.one_mul]

include hK h10 hd hall hlen hfer hq in
/-- **2λ = 1, 2 ≠ 0, h odd ⇒ Hv(λ) = 0.** -/
theorem hasse_half (j : Nat) (hn : n + 1 = 2 * (2 * j + 1)) (lam : R) (h2 : castN K 2 ≠ K.zero)
    (hl : K.mul (castN K 2) lam = K.one) : Hv K (2 * j + 1) lam = K.zero := by
  have hsym : sub K K.one lam = lam := by
    rw [← hl]; unfold sub; lib_ring
  have e := hasse_refl K hK h10 els hd hall n hlen hfer hq (2 * j + 1) hn lam
  rw [hsym, show pw K (K.neg K.one) (2 * j + 1) = K.mul (pw K (K.neg K.one) (2 * j)) (K.neg K.one) from rfl,
    LibWilson.pw_neg_one_even] at e
  generalize Hv K (2 * j + 1) lam = H at e ⊢
  have e2 : K.mul (castN K 2) H = K.zero := by
    have : K.mul (castN K 2) H = K.add H (K.neg (K.mul (K.mul K.one (K.neg K.one)) H)) := by lib_ring
    rw [this, ← e]; lib_ring
  exact DetChain.inj1 K hK _ _ h2 e2
end FF

end LibLegSymm

#print axioms LibLegSymm.legF_refl
#print axioms LibLegSymm.pw_neg
#print axioms LibLegSymm.neg_one_sq
#print axioms LibLegSymm.sum_refl
#print axioms LibLegSymm.leg_refl
#print axioms LibLegSymm.hasse_refl
#print axioms LibLegSymm.hasse_half
