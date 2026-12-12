/-
  lang/SplitCnt11 — T51 / G4 (b2), (E1b uniform) step (U1′) at a split prime, in coordinates: O/p ≅ 𝔽_p × 𝔽_p
  (N = product of the two coordinates), the ideals I_c ↔ a_i = c_i b_i with c₁c₂ = −1, the two π-ideals ↔
  {a₁ = 0, b₂ = 0} and {a₂ = 0, b₁ = 0}.  **Every (a, b) ≠ 0 with a₁a₂ + b₁b₂ = 0 lies in exactly one of them**:
    cnt + [a₁ = 0 ∧ b₂ = 0] + [a₂ = 0 ∧ b₁ = 0] = 1,
    cnt = #{(c₁, c₂) : c₁c₂ + 1 = 0, c₁b₁ = a₁, c₂b₂ = a₂}.
  Cases on b₁, b₂ = 0; the sums are evaluated by pick_div (Σ_u [u b = a] G u = G(a/b)) and LinCount.inner.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.LinCount
import lang.BijCount
import lang.Pairs
import lang.G4Gen
import lang.HeckePrime
import lib.RingTac
import lib.IntRing

namespace SplitCnt11

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

abbrev dl (x y : Zp (2 * m + 1 + 1)) : Int := delta LibInt.intR x y

/-- the inverse b^(p−2). -/
abbrev iv (b : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := Frobenius.pw (𝔽) b (2 * m + 1)

theorem iv_mul (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b : Zp (2 * m + 1 + 1))
    (hb : b ≠ (𝔽).zero) : (𝔽).mul (iv m b) b = (𝔽).one :=
  inv_exists (2 * m + 1) hpr b hb

theorem iv_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1))
    (ha : a ≠ (𝔽).zero) (hb : b ≠ (𝔽).zero) : (𝔽).mul a (iv m b) ≠ (𝔽).zero := fun e => by
  rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
  · exact ha e1
  · apply PowerSum.one_ne_zero' (2 * m + 1)
    rw [← iv_mul m hpr b hb, e1]
    lib_ring

/-- **Σ_u [u b = a] · G u = G(a / b).** -/
theorem pick_div (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1))
    (hb : b ≠ (𝔽).zero) (G : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun u => dl m ((𝔽).mul u b) a * G u) (L m) = G ((𝔽).mul a (iv m b)) := by
  have hv := iv_mul m hpr b hb
  have e : ∀ u, dl m ((𝔽).mul u b) a * G u = (LibInt.intR).mul (delta LibInt.intR u ((𝔽).mul a (iv m b))) (G u) := by
    intro u
    by_cases h : (𝔽).mul u b = a
    · have hu : u = (𝔽).mul a (iv m b) := by
        rw [← h]
        calc u = (𝔽).mul u ((𝔽).mul (iv m b) b) := by rw [hv]; lib_ring
          _ = (𝔽).mul ((𝔽).mul u b) (iv m b) := by lib_ring
      rw [show dl m ((𝔽).mul u b) a = 1 from Pairs.dg_one _ _ h, Pairs.dg_one _ _ hu]
      rfl
    · have hu : u ≠ (𝔽).mul a (iv m b) := fun e => h (by
        rw [e]
        calc (𝔽).mul ((𝔽).mul a (iv m b)) b = (𝔽).mul a ((𝔽).mul (iv m b) b) := by lib_ring
          _ = a := by rw [hv]; lib_ring)
      rw [show dl m ((𝔽).mul u b) a = 0 from Pairs.dg_zero _ _ h, Pairs.dg_zero _ _ hu]
      rfl
  rw [sumK_ext LibInt.intR _ _ e]
  exact pick LibInt.intR (L m) (CMInert.complete_allZ _ LibInt.intR) G _

/-- Σ_u [c u + 1 = 0] = 1 for c ≠ 0. -/
theorem inner_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1))
    (hc : c ≠ (𝔽).zero) :
    sumK LibInt.intR (fun u => dl m ((𝔽).add ((𝔽).mul c u) (𝔽).one) (𝔽).zero) (L m) = 1 :=
  LinCount.inner m hpr c (𝔽).one (𝔽).zero hc

/-- Σ_u [0 · u + 1 = 0] = 0. -/
theorem inner_zero :
    sumK LibInt.intR (fun u => dl m ((𝔽).add ((𝔽).mul (𝔽).zero u) (𝔽).one) (𝔽).zero) (L m) = 0 :=
  BijCount.zsumZ _ (fun u => by
    have e : (𝔽).add ((𝔽).mul (𝔽).zero u) (𝔽).one = (𝔽).one := by lib_ring
    rw [e]
    exact Pairs.dg_zero _ _ (PowerSum.one_ne_zero' (2 * m + 1))) _

/-- Σ_u [c u + 1 = 0] for c = a / b. -/
theorem inner_div (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1))
    (hb : b ≠ (𝔽).zero) :
    sumK LibInt.intR (fun u => dl m ((𝔽).add ((𝔽).mul ((𝔽).mul a (iv m b)) u) (𝔽).one) (𝔽).zero) (L m)
      = if a = (𝔽).zero then 0 else 1 := by
  by_cases ha : a = (𝔽).zero
  · rw [ite_pos' _ _ ha, ha, show (𝔽).mul (𝔽).zero (iv m b) = (𝔽).zero by lib_ring]
    exact inner_zero m
  · rw [ite_neg' _ _ ha]
    exact inner_ne m hpr _ (iv_ne m hpr a b ha hb)

/-- the summand: [c₁c₂ + 1 = 0][c₁b₁ = a₁][c₂b₂ = a₂]. -/
def T (a1 a2 b1 b2 c1 c2 : Zp (2 * m + 1 + 1)) : Int :=
  dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero * (dl m ((𝔽).mul c1 b1) a1 * dl m ((𝔽).mul c2 b2) a2)

def cnt (a1 a2 b1 b2 : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun c1 => sumK LibInt.intR (fun c2 => T m a1 a2 b1 b2 c1 c2) (L m)) (L m)

def dz (x y : Zp (2 * m + 1 + 1)) : Int := delta LibInt.intR (x, y) ((𝔽).zero, (𝔽).zero)

theorem dz_one (x y : Zp (2 * m + 1 + 1)) (hx : x = (𝔽).zero) (hy : y = (𝔽).zero) : dz m x y = 1 :=
  Pairs.dg_one _ _ (by rw [hx, hy])
theorem dz_l (x y : Zp (2 * m + 1 + 1)) (hx : x ≠ (𝔽).zero) : dz m x y = 0 :=
  Pairs.dg_zero _ _ (fun e => hx (congrArg Prod.fst e))
theorem dz_r (x y : Zp (2 * m + 1 + 1)) (hy : y ≠ (𝔽).zero) : dz m x y = 0 :=
  Pairs.dg_zero _ _ (fun e => hy (congrArg Prod.snd e))

/-- [c · 0 = a] = [a = 0] as a value. -/
theorem dl_mz (c a : Zp (2 * m + 1 + 1)) : dl m ((𝔽).mul c (𝔽).zero) a = dl m (𝔽).zero a := by
  rw [show (𝔽).mul c (𝔽).zero = (𝔽).zero by lib_ring]

/-- a term with a factor [c · 0 = a], a ≠ 0, vanishes. -/
theorem dl_mz_ne (c a : Zp (2 * m + 1 + 1)) (ha : a ≠ (𝔽).zero) : dl m ((𝔽).mul c (𝔽).zero) a = 0 := by
  rw [dl_mz]
  exact Pairs.dg_zero _ _ (fun e => ha e.symm)

theorem dl_mz_eq (c a : Zp (2 * m + 1 + 1)) (ha : a = (𝔽).zero) : dl m ((𝔽).mul c (𝔽).zero) a = 1 := by
  rw [dl_mz]
  exact Pairs.dg_one _ _ ha.symm

/-- **case b₁, b₂ ≠ 0: exactly one c.** -/
theorem cnt_both (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a1 a2 b1 b2 : Zp (2 * m + 1 + 1))
    (hb1 : b1 ≠ (𝔽).zero) (hb2 : b2 ≠ (𝔽).zero)
    (h : (𝔽).add ((𝔽).mul a1 a2) ((𝔽).mul b1 b2) = (𝔽).zero) : cnt m a1 a2 b1 b2 = 1 := by
  have in2 : ∀ c1, sumK LibInt.intR (fun c2 => T m a1 a2 b1 b2 c1 c2) (L m)
      = dl m ((𝔽).mul c1 b1) a1 * dl m ((𝔽).add ((𝔽).mul c1 ((𝔽).mul a2 (iv m b2))) (𝔽).one) (𝔽).zero := by
    intro c1
    have e : ∀ c2, T m a1 a2 b1 b2 c1 c2
        = dl m ((𝔽).mul c2 b2) a2 * (dl m ((𝔽).mul c1 b1) a1 * dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero) := by
      intro c2; unfold T; lib_int
    rw [sumK_ext LibInt.intR _ _ e]
    exact pick_div m hpr a2 b2 hb2 (fun c2 => dl m ((𝔽).mul c1 b1) a1 * dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero)
  unfold cnt
  rw [sumK_ext LibInt.intR _ _ in2]
  rw [pick_div m hpr a1 b1 hb1 (fun c1 => dl m ((𝔽).add ((𝔽).mul c1 ((𝔽).mul a2 (iv m b2))) (𝔽).one) (𝔽).zero)]
  apply Pairs.dg_one
  have v1 := iv_mul m hpr b1 hb1
  have v2 := iv_mul m hpr b2 hb2
  calc (𝔽).add ((𝔽).mul ((𝔽).mul a1 (iv m b1)) ((𝔽).mul a2 (iv m b2))) (𝔽).one
      = (𝔽).add ((𝔽).mul ((𝔽).mul (iv m b1) (iv m b2)) ((𝔽).add ((𝔽).mul a1 a2) ((𝔽).mul b1 b2)))
          ((𝔽).add (𝔽).one ((𝔽).neg ((𝔽).mul ((𝔽).mul (iv m b1) b1) ((𝔽).mul (iv m b2) b2)))) := by lib_ring
    _ = (𝔽).zero := by rw [h, v1, v2]; lib_ring

/-- **case b₁ = 0, b₂ ≠ 0, a₁ = 0: cnt = [a₂ ≠ 0].** -/
theorem cnt_b1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a2 b2 : Zp (2 * m + 1 + 1))
    (hb2 : b2 ≠ (𝔽).zero) :
    cnt m (𝔽).zero a2 (𝔽).zero b2 = if a2 = (𝔽).zero then 0 else 1 := by
  have in2 : ∀ c1, sumK LibInt.intR (fun c2 => T m (𝔽).zero a2 (𝔽).zero b2 c1 c2) (L m)
      = dl m ((𝔽).add ((𝔽).mul ((𝔽).mul a2 (iv m b2)) c1) (𝔽).one) (𝔽).zero := by
    intro c1
    have e : ∀ c2, T m (𝔽).zero a2 (𝔽).zero b2 c1 c2
        = dl m ((𝔽).mul c2 b2) a2 * dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero := by
      intro c2; unfold T
      rw [dl_mz_eq m c1 (𝔽).zero rfl]
      lib_int
    rw [sumK_ext LibInt.intR _ _ e, pick_div m hpr a2 b2 hb2 (fun c2 => dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero)]
    rw [show (𝔽).mul c1 ((𝔽).mul a2 (iv m b2)) = (𝔽).mul ((𝔽).mul a2 (iv m b2)) c1 by lib_ring]
  unfold cnt
  rw [sumK_ext LibInt.intR _ _ in2]
  exact inner_div m hpr a2 b2 hb2

/-- **case b₂ = 0, b₁ ≠ 0, a₂ = 0: cnt = [a₁ ≠ 0].** -/
theorem cnt_b2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a1 b1 : Zp (2 * m + 1 + 1))
    (hb1 : b1 ≠ (𝔽).zero) :
    cnt m a1 (𝔽).zero b1 (𝔽).zero = if a1 = (𝔽).zero then 0 else 1 := by
  unfold cnt
  rw [sumK_swap]
  have in1 : ∀ c2, sumK LibInt.intR (fun c1 => T m a1 (𝔽).zero b1 (𝔽).zero c1 c2) (L m)
      = dl m ((𝔽).add ((𝔽).mul ((𝔽).mul a1 (iv m b1)) c2) (𝔽).one) (𝔽).zero := by
    intro c2
    have e : ∀ c1, T m a1 (𝔽).zero b1 (𝔽).zero c1 c2
        = dl m ((𝔽).mul c1 b1) a1 * dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero := by
      intro c1; unfold T
      rw [dl_mz_eq m c2 (𝔽).zero rfl]
      lib_int
    rw [sumK_ext LibInt.intR _ _ e]
    exact pick_div m hpr a1 b1 hb1 (fun c1 => dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero)
  rw [sumK_ext LibInt.intR _ _ in1]
  exact inner_div m hpr a1 b1 hb1

/-- **a factor [c · 0 = a] with a ≠ 0 kills the whole count.** -/
theorem cnt_zero1 (a1 a2 b2 : Zp (2 * m + 1 + 1)) (ha1 : a1 ≠ (𝔽).zero) : cnt m a1 a2 (𝔽).zero b2 = 0 :=
  BijCount.zsumZ _ (fun c1 => BijCount.zsumZ _ (fun c2 => by
    unfold T
    rw [dl_mz_ne m c1 a1 ha1]
    show _ * (0 * _) = 0
    lib_int) _) _

theorem cnt_zero2 (a1 a2 b1 : Zp (2 * m + 1 + 1)) (ha2 : a2 ≠ (𝔽).zero) : cnt m a1 a2 b1 (𝔽).zero = 0 :=
  BijCount.zsumZ _ (fun c1 => BijCount.zsumZ _ (fun c2 => by
    unfold T
    rw [dl_mz_ne m c2 a2 ha2]
    show _ * (_ * 0) = 0
    lib_int) _) _

/-- a₁a₂ = 0 ⇒ a₁ = 0 or a₂ = 0. -/
theorem prod_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a1 a2 b1 b2 : Zp (2 * m + 1 + 1))
    (hb : b1 = (𝔽).zero ∨ b2 = (𝔽).zero) (h : (𝔽).add ((𝔽).mul a1 a2) ((𝔽).mul b1 b2) = (𝔽).zero) :
    a1 = (𝔽).zero ∨ a2 = (𝔽).zero := by
  apply G4Gen.mul_eq_zero m hpr
  rcases hb with e | e
  · rw [e] at h
    calc (𝔽).mul a1 a2 = (𝔽).add ((𝔽).mul a1 a2) ((𝔽).mul (𝔽).zero b2) := by lib_ring
      _ = (𝔽).zero := h
  · rw [e] at h
    calc (𝔽).mul a1 a2 = (𝔽).add ((𝔽).mul a1 a2) ((𝔽).mul b1 (𝔽).zero) := by lib_ring
      _ = (𝔽).zero := h

/-- **the split-prime count: every (a, b) ≠ 0 with a₁a₂ + b₁b₂ = 0 lies in exactly one ideal.** -/
theorem split_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a1 a2 b1 b2 : Zp (2 * m + 1 + 1))
    (h : (𝔽).add ((𝔽).mul a1 a2) ((𝔽).mul b1 b2) = (𝔽).zero)
    (hne : ¬ (a1 = (𝔽).zero ∧ a2 = (𝔽).zero ∧ b1 = (𝔽).zero ∧ b2 = (𝔽).zero)) :
    cnt m a1 a2 b1 b2 + dz m a1 b2 + dz m a2 b1 = 1 := by
  by_cases hb1 : b1 = (𝔽).zero
  · by_cases hb2 : b2 = (𝔽).zero
    · -- b = 0: a ≠ 0 and a₁a₂ = 0
      rw [hb1, hb2]
      rcases prod_zero m hpr a1 a2 b1 b2 (Or.inl hb1) h with ea | ea
      · have ha2 : a2 ≠ (𝔽).zero := fun e2 => hne ⟨ea, e2, hb1, hb2⟩
        rw [cnt_zero2 m a1 a2 (𝔽).zero ha2, dz_one m a1 (𝔽).zero ea rfl, dz_l m a2 (𝔽).zero ha2]
        rfl
      · have ha1 : a1 ≠ (𝔽).zero := fun e1 => hne ⟨e1, ea, hb1, hb2⟩
        rw [cnt_zero1 m a1 a2 (𝔽).zero ha1, dz_l m a1 (𝔽).zero ha1, dz_one m a2 (𝔽).zero ea rfl]
        rfl
    · -- b₁ = 0, b₂ ≠ 0
      rw [hb1]
      by_cases ha1 : a1 = (𝔽).zero
      · rw [ha1, cnt_b1 m hpr a2 b2 hb2, dz_r m (𝔽).zero b2 hb2]
        by_cases ha2 : a2 = (𝔽).zero
        · rw [ite_pos' _ _ ha2, dz_one m a2 (𝔽).zero ha2 rfl]; rfl
        · rw [ite_neg' _ _ ha2, dz_l m a2 (𝔽).zero ha2]; rfl
      · have ea2 : a2 = (𝔽).zero := by
          rcases prod_zero m hpr a1 a2 b1 b2 (Or.inl hb1) h with e | e
          · exact absurd e ha1
          · exact e
        rw [cnt_zero1 m a1 a2 b2 ha1, dz_l m a1 b2 ha1, dz_one m a2 (𝔽).zero ea2 rfl]
        rfl
  · by_cases hb2 : b2 = (𝔽).zero
    · -- b₂ = 0, b₁ ≠ 0
      rw [hb2]
      by_cases ha2 : a2 = (𝔽).zero
      · rw [ha2, cnt_b2 m hpr a1 b1 hb1, dz_r m (𝔽).zero b1 hb1]
        by_cases ha1 : a1 = (𝔽).zero
        · rw [ite_pos' _ _ ha1, dz_one m a1 (𝔽).zero ha1 rfl]; rfl
        · rw [ite_neg' _ _ ha1, dz_l m a1 (𝔽).zero ha1]; rfl
      · have ea1 : a1 = (𝔽).zero := by
          rcases prod_zero m hpr a1 a2 b1 b2 (Or.inr hb2) h with e | e
          · exact e
          · exact absurd e ha2
        rw [cnt_zero2 m a1 a2 b1 ha2, dz_one m a1 (𝔽).zero ea1 rfl, dz_l m a2 b1 ha2]
        rfl
    · rw [cnt_both m hpr a1 a2 b1 b2 hb1 hb2 h, dz_r m a1 b2 hb2, dz_r m a2 b1 hb1]
      rfl

end SplitCnt11

#print axioms SplitCnt11.dl
#print axioms SplitCnt11.iv
#print axioms SplitCnt11.iv_mul
#print axioms SplitCnt11.iv_ne
#print axioms SplitCnt11.pick_div
#print axioms SplitCnt11.inner_ne
#print axioms SplitCnt11.inner_zero
#print axioms SplitCnt11.inner_div
#print axioms SplitCnt11.T
#print axioms SplitCnt11.cnt
#print axioms SplitCnt11.dz
#print axioms SplitCnt11.dz_one
#print axioms SplitCnt11.dz_l
#print axioms SplitCnt11.dz_r
#print axioms SplitCnt11.dl_mz
#print axioms SplitCnt11.dl_mz_ne
#print axioms SplitCnt11.dl_mz_eq
#print axioms SplitCnt11.cnt_both
#print axioms SplitCnt11.cnt_b1
#print axioms SplitCnt11.cnt_b2
#print axioms SplitCnt11.cnt_zero1
#print axioms SplitCnt11.cnt_zero2
#print axioms SplitCnt11.prod_zero
#print axioms SplitCnt11.split_count
