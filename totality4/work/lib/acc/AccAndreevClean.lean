/-
  lib/acc/AccAndreevClean.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 179 (Shrink, Sh3 amplification):
  closed form of the Andreev-Subbotovskaya bound. The shrinkage product obeys A_{k,m}^2·m^3 ≤ nc_{k,m}^2·r^3 with
  r = m − k (a_sq: each step uses (m+2)(2m+1)^2 ≤ 4(m+1)^3, the inequality behind par_lb), and the additive tail is
  B_{k,m} ≤ k·nc_{k,m} (ab_le). Hence, under the hypotheses of andreev_lb, any Y with Y + 2k ≤ X satisfies
  Y^2·m^3 ≤ 4·L(F)^2·r^3 (andreev_clean): L(F) ≥ (X − 2k)/2·(m/r)^{3/2}.
    poly4, a_sq, ab_le, nc_pos, andreev_clean
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndreevLb

namespace LibAccAndreevClean
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccSubbotIter LibAccAndreevFam
open LibAccAndreevTT LibAccAndreevCount LibAccAndreevKD LibAccAndreevLb

theorem poly4 (j : Nat) : 4 * ((j + 1) * (j + 1) * (j + 1)) = (2 * j + 1) * (2 * j + 1) * (j + 2) + (3 * j + 2) := by
  lib_nat

/-- the shrinkage product: A^2·m^3 ≤ nc^2·r^3. -/
theorem a_sq : ∀ (k r : Nat), A k (k + r + 1) * A k (k + r + 1) * ((k + r + 1) * (k + r + 1) * (k + r + 1)) ≤
    nc k (k + r + 1) * nc k (k + r + 1) * ((r + 1) * (r + 1) * (r + 1))
  | 0, r => by
    show 1 * 1 * _ ≤ 1 * 1 * _
    have e : 0 + r + 1 = r + 1 := by lib_nat
    rw [e]
    exact Nat.le_refl _
  | k + 1, r => by
    have ih := a_sq k r
    have e : k + 1 + r + 1 = (k + r) + 2 := by lib_nat
    have e2 : k + r + 1 = (k + r) + 1 := rfl
    rw [e]
    show (2 * (k + r) + 1) * A k (k + r + 1) * ((2 * (k + r) + 1) * A k (k + r + 1)) * ((k + r + 2) * (k + r + 2) * (k + r + 2)) ≤
      2 * (k + r + 2) * nc k (k + r + 1) * (2 * (k + r + 2) * nc k (k + r + 1)) * ((r + 1) * (r + 1) * (r + 1))
    generalize hJ : k + r = j at ih
    generalize A k (j + 1) = a at ih
    generalize nc k (j + 1) = c at ih
    generalize (r + 1) * (r + 1) * (r + 1) = R at ih
    have p := poly4 j
    have lhs : (2 * j + 1) * a * ((2 * j + 1) * a) * ((j + 2) * (j + 2) * (j + 2)) =
        (j + 2) * (j + 2) * (a * a * ((2 * j + 1) * (2 * j + 1) * (j + 2))) := by lib_nat
    have mid : (j + 2) * (j + 2) * (a * a * ((2 * j + 1) * (2 * j + 1) * (j + 2))) ≤
        (j + 2) * (j + 2) * (4 * (a * a * ((j + 1) * (j + 1) * (j + 1)))) := by
      refine Nat.mul_le_mul_left _ ?_
      have : a * a * ((2 * j + 1) * (2 * j + 1) * (j + 2)) ≤ a * a * (4 * ((j + 1) * (j + 1) * (j + 1))) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ (3 * j + 2)) (Nat.le_of_eq p.symm))
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      generalize a * a = q
      generalize (j + 1) * (j + 1) * (j + 1) = w
      lib_nat
    have rhs : (j + 2) * (j + 2) * (4 * (c * c * R)) = 2 * (j + 2) * c * (2 * (j + 2) * c) * R := by lib_nat
    rw [lhs]
    exact Nat.le_trans mid (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 ih)) (Nat.le_of_eq rhs))

/-- A ≤ nc and B ≤ k·nc. -/
theorem ab_le : ∀ (k m : Nat), A k m ≤ nc k m ∧ B k m ≤ k * nc k m
  | 0, _ => ⟨Nat.le_refl 1, Nat.zero_le _⟩
  | _ + 1, 0 => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | _ + 1, 1 => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | k + 1, j + 2 => by
    have ih := ab_le k (j + 1)
    refine ⟨?_, ?_⟩
    · show (2 * j + 1) * A k (j + 1) ≤ 2 * (j + 1 + 1) * nc k (j + 1)
      exact Nat.mul_le_mul (Nat.le_trans (Nat.le_add_right (2 * j + 1) 3) (Nat.le_of_eq (by lib_nat))) ih.1
    · show A k (j + 1) + 2 * (j + 2) * B k (j + 1) ≤ (k + 1) * (2 * (j + 1 + 1) * nc k (j + 1))
      have h1 : A k (j + 1) ≤ 2 * (j + 2) * nc k (j + 1) :=
        Nat.le_trans ih.1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_trans
          (Nat.le_add_left 1 (2 * j + 3)) (Nat.le_of_eq (by lib_nat)))))
      have h2 : 2 * (j + 2) * B k (j + 1) ≤ 2 * (j + 2) * (k * nc k (j + 1)) := Nat.mul_le_mul_left _ ih.2
      refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
      generalize nc k (j + 1) = c
      lib_nat

theorem nc_pos : ∀ (k r : Nat), 1 ≤ nc k (k + r)
  | 0, _ => Nat.le_refl 1
  | k + 1, r => by
    have e : k + 1 + r = (k + r) + 1 := by lib_nat
    rw [e]
    show 1 ≤ 2 * (k + r + 1) * nc k (k + r)
    exact Nat.le_trans (nc_pos k r) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left 1 (2 * (k + r) + 1)) (Nat.le_of_eq (by lib_nat)))))

/-- **Andreev-Subbotovskaya, closed form.** -/
theorem andreev_clean (f : List Bool → Bool) (blk : Nat → Nat) (J : List Nat) (X : Nat)
    (H : ∀ (R : List Nat) (p : Nat → Bool) (r : Sum Bool BF), nd R → (∀ j, memB j J = true → (blkL blk j R).length = 1) →
      (∀ x, evR x r = gf f blk J R p x) → X ≤ lvR r)
    (k r b : Nat) (S : List Nat) (p : Nat → Bool) (F : BF) (hS : nd S) (hlen : S.length = k + r + 1)
    (ho : outVar S F = none) (hF : ∀ x, ev x F = gf f blk J S p x)
    (hb : ∀ j, memB j J = true → (blkL blk j S).length = b) (hpos : 1 ≤ ff S.length b)
    (hdens : 2 * J.length * ff k b ≤ ff S.length b) (Y : Nat) (hY : Y + 2 * k ≤ X) :
    Y * Y * ((k + r + 1) * (k + r + 1) * (k + r + 1)) ≤ 4 * (lv F * lv F) * ((r + 1) * (r + 1) * (r + 1)) := by
  have hk : k + 1 ≤ S.length := by rw [hlen]; exact Nat.succ_le_succ (Nat.le_add_right _ _)
  have h := andreev_lb f blk J X H k b S p F hS hk ho hF hb hpos hdens
  rw [nc_len k S hS, hlen] at h
  have hab := ab_le k (k + r + 1)
  generalize hn : nc k (k + r + 1) = n at h hab
  generalize hA : A k (k + r + 1) = a at h hab
  generalize B k (k + r + 1) = bb at h hab
  -- n·(Y + 2k) ≤ n·X ≤ 2aL + 2bb ≤ 2aL + 2kn, so n·Y ≤ 2aL
  have h1 : n * Y + n * (2 * k) ≤ 2 * a * lv F + n * (2 * k) := by
    have h0 := Nat.le_trans (Nat.mul_le_mul_left n hY) h
    have e1 : n * Y + n * (2 * k) = n * (Y + 2 * k) := by lib_nat
    have e2 : 2 * (a * lv F + bb) = 2 * a * lv F + 2 * bb := by
      generalize lv F = L
      lib_nat
    have e3 : 2 * (k * n) = n * (2 * k) := by lib_nat
    rw [e1]
    refine Nat.le_trans h0 ?_
    rw [e2, ← e3]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hab.2) _
  have h2 : n * Y ≤ 2 * a * lv F :=
    match Nat.lt_or_ge (2 * a * lv F) (n * Y) with
    | Or.inr hge => hge
    | Or.inl hlt => absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt _) h1) (Nat.lt_irrefl _)
  have h3 := Nat.mul_le_mul h2 h2
  have hsq := a_sq k r
  rw [hA, hn] at hsq
  have h4 : n * n * (Y * Y * ((k + r + 1) * (k + r + 1) * (k + r + 1))) ≤
      n * n * (4 * (lv F * lv F) * ((r + 1) * (r + 1) * (r + 1))) := by
    have e1 : n * n * (Y * Y * ((k + r + 1) * (k + r + 1) * (k + r + 1))) =
        n * Y * (n * Y) * ((k + r + 1) * (k + r + 1) * (k + r + 1)) := by
      generalize (k + r + 1) * (k + r + 1) * (k + r + 1) = M
      lib_nat
    have e2 : 2 * a * lv F * (2 * a * lv F) * ((k + r + 1) * (k + r + 1) * (k + r + 1)) =
        4 * (lv F * lv F) * (a * a * ((k + r + 1) * (k + r + 1) * (k + r + 1))) := by
      generalize (k + r + 1) * (k + r + 1) * (k + r + 1) = M
      generalize lv F = L
      lib_nat
    have e3 : 4 * (lv F * lv F) * (n * n * ((r + 1) * (r + 1) * (r + 1))) =
        n * n * (4 * (lv F * lv F) * ((r + 1) * (r + 1) * (r + 1))) := by
      generalize (r + 1) * (r + 1) * (r + 1) = R
      generalize lv F = L
      lib_nat
    rw [e1]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h3) (Nat.le_trans (Nat.le_of_eq e2)
      (Nat.le_trans (Nat.mul_le_mul_left _ hsq) (Nat.le_of_eq e3)))
  have hnp : 0 < n * n := by
    have := nc_pos k (r + 1)
    rw [show k + (r + 1) = k + r + 1 by lib_nat, hn] at this
    exact Nat.mul_pos this this
  exact Nat.le_of_mul_le_mul_left h4 hnp

end LibAccAndreevClean

#print axioms LibAccAndreevClean.poly4
#print axioms LibAccAndreevClean.a_sq
#print axioms LibAccAndreevClean.ab_le
#print axioms LibAccAndreevClean.nc_pos
#print axioms LibAccAndreevClean.andreev_clean
