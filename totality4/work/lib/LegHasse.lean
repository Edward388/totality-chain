/-
  lib/LegHasse.lean — T46 shared library, cycle 229: Hasse polynomial of the Legendre family.

  Finite field data (LibFFSum: els, |els| = q = n + 2, Fermat, q·1 = 0), q − 1 = n + 1 = 2h:
    expand        (x(x−1)(x−λ))^h = Σ_{i,j ≤ h} c_ij x^(h + i + (h − j)),  c_ij = C(h,i)(−1)^(h−i) C(h,j)(−λ)^j
    sum_single    sum with only one nonzero term
    powsum_e      Σ_x x^(h + i + (h − j)) = −1 (i = j), 0 (i ≠ j)        (i, j ≤ h)
    leg_hasse     Σ_x (x(x−1)(x−λ))^h = −(−1)^h Σ_{i ≤ h} C(h,i)² λ^i
    leg_hasse_Fp  𝔽_p version (p = 2m + 3, allZN)
  (a_p mod p of y² = x(x−1)(x−λ) is the Hasse polynomial H_p(λ) = Σ C(h,i)² λ^i; supersingular ⇔ H_p(λ) = 0.
   Legendre-form generalization of agent1 FinHasse (x³ − x), FinHasseD (x³ + D).)
  Lean 4 core only, no axioms.
-/
import lib.CentralBinom2
import lib.FFPoly
import lib.FFInst

namespace LibLegHasse
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum

section
variable {R : Type} (K : CRing R)

def cc (lam : R) (h i j : Nat) : R :=
  K.mul (K.mul (castN K (C h i)) (pw K (K.neg K.one) (h - i))) (K.mul (castN K (C h j)) (pw K (K.neg lam) j))

theorem mulss {A B : Type} (f : A → R) (g : B → R) (as : List A) (bs : List B) :
    K.mul (sum (toSemi K) f as) (sum (toSemi K) g bs) = sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (f a) (g b)) bs) as :=
  sum_mul_sum (toSemi K) f g as bs

theorem mulS {A : Type} (c : R) (f : A → R) (l : List A) :
    K.mul c (sum (toSemi K) f l) = sum (toSemi K) (fun a => K.mul c (f a)) l := mul_sum (toSemi K) c f l

def legF (lam x : R) : R := K.mul (K.mul x (sub K x K.one)) (sub K x lam)

theorem expand (lam x : R) (h : Nat) :
    pw K (legF K lam x) h = sum (toSemi K) (fun i => sum (toSemi K)
      (fun j => K.mul (cc K lam h i j) (pw K x (h + i + (h - j)))) (rng (h + 1))) (rng (h + 1)) := by
  unfold legF
  rw [LibCentralBinom2.pw_mul, LibCentralBinom2.pw_mul]
  rw [show sub K x K.one = K.add x (K.neg K.one) from rfl, show sub K x lam = K.add (K.neg lam) x by unfold sub; lib_ring,
    binom K x (K.neg K.one) h, binom K (K.neg lam) x h]
  have e1 : ∀ (P A B : R), K.mul (K.mul P A) B = K.mul P (K.mul A B) := fun P A B => by lib_ring
  rw [e1, mulss, mulS]
  apply sum_ext (toSemi K); intro i
  show K.mul (pw K x h) (sum (toSemi K) _ _) = _
  rw [mulS]
  apply sum_ext (toSemi K); intro j
  show K.mul (pw K x h) (K.mul (LibBinom.T K x (K.neg K.one) h i) (LibBinom.T K (K.neg lam) x h j)) = _
  unfold LibBinom.T cc
  rw [LibEuler.pw_add_r K x (h + i), LibEuler.pw_add_r K x h]
  lib_ring

theorem sum_single (F : Nat → R) (t : Nat) : ∀ m, t < m → (∀ j, j < m → j ≠ t → F j = K.zero) →
    sum (toSemi K) F (rng m) = F t
  | 0, ht, _ => absurd ht (Nat.not_lt_zero _)
  | m + 1, ht, hF => by
    rw [sum_rng_succ]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
    | inl e =>
      rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => hF j (Nat.lt_succ_of_lt (mem_rng hj))
        (fun ej => Nat.lt_irrefl m (by have := mem_rng hj; rw [ej, e] at this; exact this))), show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _, e]
      show K.add K.zero (F m) = F m; exact K.zero_add _
    | inr hlt =>
      rw [sum_single F t m hlt (fun j hj hne => hF j (Nat.lt_succ_of_lt hj) hne),
        hF m (Nat.lt_succ_self m) (fun e => Nat.lt_irrefl m (e ▸ hlt))]
      show K.add (F t) K.zero = F t; lib_ring

theorem pw_zero_succ (m : Nat) : pw K K.zero (m + 1) = K.zero := by
  show K.mul (pw K K.zero m) K.zero = K.zero; lib_ring

/-- Diagonal coefficient: c_ii = (−1)^h C(h,i)² λ^i. -/
theorem cc_diag (lam : R) (h i : Nat) (hi : i ≤ h) :
    cc K lam h i i = K.mul (pw K (K.neg K.one) h) (K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K lam i)) := by
  unfold cc
  rw [show K.neg lam = K.mul (K.neg K.one) lam by lib_ring, LibCentralBinom2.pw_mul]
  have e : pw K (K.neg K.one) h = K.mul (pw K (K.neg K.one) (h - i)) (pw K (K.neg K.one) i) := by
    rw [← LibEuler.pw_add_r, LibNatSub.sub_add hi]
  rw [e]; lib_ring
end

section FF
variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hd hall hlen hfer hq hn in
theorem powsum_diag (i : Nat) (hi : i ≤ h) : sum (toSemi K) (fun x => pw K x (h + i + (h - i))) els = K.neg K.one := by
  have e : h + i + (h - i) = (n + 1) * (0 + 1) := by
    rw [hn]; obtain ⟨d, ed⟩ := LibNatSub.le_ex hi; rw [ed, LibNatSub.add_sub_l]; lib_nat
  rw [e]; exact powsum_div K els hd hall n hlen hfer hq 0

include hK h10 hd hall hlen hfer hq hn in
theorem powsum_off (i j : Nat) (hi : i ≤ h) (hj : j ≤ h) (hne : j ≠ i) :
    sum (toSemi K) (fun x => pw K x (h + i + (h - j))) els = K.zero := by
  cases Nat.lt_or_ge i j with
  | inl hij =>
    obtain ⟨u, eu⟩ := LibNatSub.le_ex (show i + 1 ≤ j from hij)
    obtain ⟨d, ed⟩ := LibNatSub.le_ex hj
    have hE : n + 1 = (h + i + (h - j)) + 1 + u := by
      rw [hn, ed, LibNatSub.add_sub_l, eu]; lib_nat
    apply powsum_low K hK h10 els hd hall n hlen hfer hq
    rw [hE]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  | inr hji =>
    have hji' : j < i := Nat.lt_of_le_of_ne hji hne
    obtain ⟨u, eu⟩ := LibNatSub.le_ex (show j + 1 ≤ i from hji')
    obtain ⟨d, ed⟩ := LibNatSub.le_ex hi
    have hh : h = j + (1 + u + d) := by rw [ed, eu]; lib_nat
    have hE : h + i + (h - j) = (n + 1) + (u + 1) := by
      rw [hn, show h - j = 1 + u + d by rw [hh, LibNatSub.add_sub_l], hh, eu]; lib_nat
    have hr : u + 1 < n + 1 := by
      rw [hn, hh]
      show u + 1 + 1 ≤ 2 * (j + (1 + u + d))
      rw [show 2 * (j + (1 + u + d)) = (u + 1 + 1) + (2 * j + u + 2 * d) by lib_nat]
      exact Nat.le_add_right _ _
    rw [hE]
    rw [sum_ext (toSemi K) _ (fun x => pw K x (u + 1)) (fun x => by
      by_cases hx : x = K.zero
      · rw [hx, show n + 1 + (u + 1) = (n + 1 + u) + 1 by lib_nat, pw_zero_succ, pw_zero_succ]
      · rw [LibEuler.pw_add_r, hfer x hx]; exact K.one_mul _)]
    exact powsum_low K hK h10 els hd hall n hlen hfer hq (u + 1) hr

include hK h10 hd hall hlen hfer hq hn in
/-- **Hasse polynomial of the Legendre family.** Σ_x (x(x−1)(x−λ))^h = −(−1)^h Σ_{i ≤ h} C(h,i)² λ^i. -/
theorem leg_hasse (lam : R) :
    sum (toSemi K) (fun x => pw K (legF K lam x) h) els
      = K.neg (K.mul (pw K (K.neg K.one) h)
          (sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K lam i)) (rng (h + 1)))) := by
  rw [sum_ext (toSemi K) _ _ (fun x => expand K lam x h), sum_swap (toSemi K)]
  rw [mulS, ← sum_neg]
  apply sum_ext_mem (toSemi K); intro i hi
  have hih : i ≤ h := Nat.le_of_lt_succ (mem_rng hi)
  rw [sum_swap (toSemi K)]
  rw [sum_ext (toSemi K) _ (fun j => K.mul (cc K lam h i j) (sum (toSemi K) (fun x => pw K x (h + i + (h - j))) els))
    (fun j => (mulS K _ _ _).symm)]
  rw [sum_single K _ i (h + 1) (mem_rng hi) (fun j hj hne => by
    rw [powsum_off K hK h10 els hd hall n hlen hfer hq h hn i j hih (Nat.le_of_lt_succ hj) hne]; lib_ring)]
  rw [powsum_diag K els hd hall n hlen hfer hq h hn i hih, cc_diag K lam h i hih]
  lib_ring
end FF

open LibMod LibZp LibEulerCrit in
/-- **𝔽_p version** (p = 2m + 3 prime, h = m + 1). -/
theorem leg_hasse_Fp (m : Nat) (hp : Prime1 (k m)) (lam : ZN (k m)) :
    sum (toSemi (znR (k m))) (fun x => pw (znR (k m)) (legF (znR (k m)) lam x) (m + 1)) (allZN m)
      = (znR (k m)).neg ((znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (m + 1))
          (sum (toSemi (znR (k m))) (fun i => (znR (k m)).mul ((znR (k m)).mul (castN (znR (k m)) (C (m + 1) i))
            (castN (znR (k m)) (C (m + 1) i))) (pw (znR (k m)) lam i)) (rng (m + 1 + 1)))) :=
  leg_hasse (znR (k m)) (zp_noZD (k m) hp) (LibCubicCrit.one_ne_zero' m) (allZN m) (LibFFInst.dist_allZN m)
    (LibFFInst.mem_allZN m) (2 * m + 1)
    (by rw [LibJac.len_allZN m]; show 2 * (m + 1) + 1 = 2 * m + 1 + 2; lib_nat)
    (fun x hx => LibFermat.fermat_unit (k m) hp x hx) (LibFFInst.castN_p_zero m) (m + 1) (by lib_nat) lam

end LibLegHasse

#print axioms LibLegHasse.expand
#print axioms LibLegHasse.sum_single
#print axioms LibLegHasse.cc_diag
#print axioms LibLegHasse.powsum_diag
#print axioms LibLegHasse.powsum_off
#print axioms LibLegHasse.leg_hasse
#print axioms LibLegHasse.leg_hasse_Fp

#print axioms LibLegHasse.mulss
#print axioms LibLegHasse.mulS
#print axioms LibLegHasse.pw_zero_succ
