/-
  lib/SU2PathRefl.lean — T46 shared library: the reflection principle for half-line walks Pw(b, i, c) (lib/SU2PathCK).
    Fr b k       free walks on the integers of length b with displacement k (Fr (b+1) (k+1) = Fr b k + Fr b (k+2))
    ad i c       |i − c| by structural recursion
    Fr_far       b < k  ->  Fr b k = 0
    dl_ad        dl i c = dl 0 (ad i c)
    ad_step      the three shapes of (ad i c, ad i (c+1), ad i (c+2))
    refl_path    Pw(b, i, c) + Fr(b, i + c + 2) = Fr(b, |i − c|)          (reflection principle)
    Fr_binom     Fr(k + 2u, k) = C(k + 2u, u)
    ballot       Bf(b, c) + Fr(b, c + 2) = Fr(b, c)
    refl_check   spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2PathFar

namespace LibSU2PathRefl
open LibSatoTateExp (Bf)
open LibBinom LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2PathMoments LibSU2BfMoments LibSU2PathFar

/-- Free walks of length b with displacement k on the integers (k ≥ 0; displacement −k has the same count). -/
def Fr : Nat → Nat → Nat
  | 0 => fun k => dl 0 k
  | b + 1 => fun k => match k with
    | 0 => 2 * Fr b 1
    | k + 1 => Fr b k + Fr b (k + 2)

/-- |i − c| by structural recursion on i. -/
def ad : Nat → Nat → Nat
  | 0 => fun c => c
  | i + 1 => fun c => match c with
    | 0 => i + 1
    | c + 1 => ad i c

theorem Fr_succ (b k : Nat) : Fr (b + 1) (k + 1) = Fr b k + Fr b (k + 2) := rfl
theorem Fr_succ0 (b : Nat) : Fr (b + 1) 0 = 2 * Fr b 1 := rfl

/-- **Fr b k = 0 for k > b.** -/
theorem Fr_far : ∀ b k, b < k → Fr b k = 0
  | 0, k + 1, _ => rfl
  | b + 1, k + 1, h => by
    have h1 : b < k := Nat.lt_of_succ_lt_succ h
    rw [Fr_succ, Fr_far b k h1, Fr_far b (k + 2) (Nat.lt_trans h1 (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))]

theorem ad_zero_right : ∀ i, ad i 0 = i
  | 0 => rfl
  | _ + 1 => rfl

theorem dl_succ (i c : Nat) : dl (i + 1) (c + 1) = dl i c := rfl

/-- **dl i c = dl 0 |i − c|.** -/
theorem dl_ad : ∀ i c, dl i c = dl 0 (ad i c)
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | i + 1, c + 1 => by rw [dl_succ]; exact dl_ad i c

/-- **Three shapes: going up, going down, or passing through 0.** -/
theorem ad_step : ∀ i c,
    (ad i (c + 1) = ad i c + 1 ∧ ad i (c + 2) = ad i c + 2) ∨
    (ad i c = ad i (c + 1) + 1 ∧ ad i (c + 1) = ad i (c + 2) + 1) ∨
    (ad i (c + 1) = 0 ∧ ad i c = 1 ∧ ad i (c + 2) = 1)
  | 0, _ => Or.inl ⟨rfl, rfl⟩
  | 0 + 1, 0 => Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  | k + 1 + 1, 0 => Or.inr (Or.inl ⟨rfl, by show ad (k + 1) 0 = ad k 0 + 1; rw [ad_zero_right, ad_zero_right]⟩)
  | i + 1, c + 1 => ad_step i c

theorem two_mul' (x : Nat) : 2 * x = x + x := by lib_nat

/-- **Reflection principle: Pw(b, i, c) + Fr(b, i + c + 2) = Fr(b, |i − c|).** -/
theorem refl_path : ∀ b i c, Pw b i c + Fr b (i + c + 2) = Fr b (ad i c)
  | 0, i, c => by
    show dl i c + dl 0 (i + c + 1 + 1) = dl 0 (ad i c)
    rw [dl_ad i c]; rfl
  | b + 1, i, 0 => by
    show Pw b i 1 + Fr (b + 1) (i + 0 + 1 + 1) = Fr (b + 1) (ad i 0)
    rw [Fr_succ, ad_zero_right, show i + 0 + 1 = i + 1 + 0 by lib_nat,
      show Pw b i 1 + (Fr b (i + 1 + 0) + Fr b (i + 1 + 0 + 2)) = (Pw b i 1 + Fr b (i + 1 + 2)) + Fr b (i + 1) by
        rw [show i + 1 + 0 = i + 1 by lib_nat]; generalize Pw b i 1 = p; generalize Fr b (i + 1) = x; generalize Fr b (i + 1 + 2) = y; lib_nat,
      refl_path b i 1]
    match i with
    | 0 => show Fr b 1 + Fr b 1 = 2 * Fr b 1; exact (two_mul' _).symm
    | k + 1 =>
      show Fr b (ad k 0) + Fr b (k + 1 + 1) = Fr b k + Fr b (k + 2)
      rw [ad_zero_right]
  | b + 1, i, c + 1 => by
    show Pw b i c + Pw b i (c + 2) + Fr (b + 1) (i + (c + 1) + 1 + 1) = Fr (b + 1) (ad i (c + 1))
    rw [show i + (c + 1) + 1 + 1 = (i + c + 2) + 1 by lib_nat, Fr_succ,
      show Pw b i c + Pw b i (c + 2) + (Fr b (i + c + 2) + Fr b (i + c + 2 + 2))
        = (Pw b i c + Fr b (i + c + 2)) + (Pw b i (c + 2) + Fr b (i + (c + 2) + 2)) by
        rw [show i + (c + 2) + 2 = i + c + 2 + 2 by lib_nat]
        generalize Pw b i c = p; generalize Pw b i (c + 2) = q; generalize Fr b (i + c + 2) = x
        generalize Fr b (i + c + 2 + 2) = y; lib_nat,
      refl_path b i c, refl_path b i (c + 2)]
    match ad_step i c with
    | Or.inl ⟨h1, h2⟩ => rw [h1, h2, Fr_succ]
    | Or.inr (Or.inl ⟨h1, h2⟩) => rw [h1, h2, Fr_succ]; exact Nat.add_comm _ _
    | Or.inr (Or.inr ⟨h1, h2, h3⟩) => rw [h1, h2, h3, Fr_succ0]; exact (two_mul' _).symm

theorem ad_add : ∀ i x, ad (i + x) i = x
  | 0, x => by rw [Nat.zero_add]; exact ad_zero_right x
  | i + 1, x => by rw [show i + 1 + x = (i + x) + 1 by lib_nat]; exact ad_add i x

/-- **Free counts are binomial: Fr(b + 2u, b) = C(b + 2u, u)  (displacement b, u steps against it).** -/
theorem Fr_binom (k u : Nat) : Fr (k + 2 * u) k = C (k + 2 * u) u := by
  have r := refl_path (k + 2 * u) (0 + (k + 2 * u)) (0 + 2 * u)
  rw [far_binom (k + 2 * u) 0 u,
    Fr_far (k + 2 * u) (0 + (k + 2 * u) + (0 + 2 * u) + 2)
      (by rw [show 0 + (k + 2 * u) + (0 + 2 * u) + 2 = (k + 2 * u) + (2 * u + 1) + 1 by lib_nat]
          exact Nat.lt_succ_of_le (Nat.le_add_right _ _)),
    Nat.add_zero, show 0 + (k + 2 * u) = (0 + 2 * u) + k by lib_nat, ad_add] at r
  exact r.symm

/-- **Ballot: Bf(b, c) + Fr(b, c + 2) = Fr(b, c).** -/
theorem ballot (b c : Nat) : Bf b c + Fr b (c + 2) = Fr b c := by
  have r := refl_path b 0 c
  rw [Pw_Bf, Nat.zero_add] at r
  exact r

/-- **Spot checks.** -/
theorem refl_check : Fr 6 2 = 15 ∧ Bf 6 0 = 5 ∧ Fr 6 0 + Pw 4 3 1 = 20 + 4 ∧ Pw 5 2 1 + Fr 5 5 = Fr 5 1 := by decide

end LibSU2PathRefl

#print axioms LibSU2PathRefl.Fr_far
#print axioms LibSU2PathRefl.dl_ad
#print axioms LibSU2PathRefl.ad_step
#print axioms LibSU2PathRefl.refl_path
#print axioms LibSU2PathRefl.Fr_binom
#print axioms LibSU2PathRefl.ballot
#print axioms LibSU2PathRefl.refl_check

#print axioms LibSU2PathRefl.Fr_succ
#print axioms LibSU2PathRefl.Fr_succ0
#print axioms LibSU2PathRefl.ad_zero_right
#print axioms LibSU2PathRefl.dl_succ
#print axioms LibSU2PathRefl.two_mul'
#print axioms LibSU2PathRefl.ad_add
