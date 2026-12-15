/-
  ym/FamObs — T45C-g5 step g5-8: the time-indexed observable of a general observable F₀ (e.g. a linear combination
  of a finite family, ym/FamLin) supported on the links at times ≤ m₀, and the hypotheses of ym/ObsForm for it with
  width w = m₀ + 1:
      O t = S^t F₀                    (t < K + 1, below the reflection plane)
      O t = θ S^(2K+1−t) F₀           (t ≥ K + 1, the mirror image)
    lowV_PL      the links at times ≤ m < H are plane-or-lower variables (LatVars.PL)
    O_lo, O_hi   the two halves
    sPow_add, sPow_mul, zsPow   S^(j+k) = S^k S^j, S^k is multiplicative, Z_N(S^k X) = Z_N(X)
    key          Z(Y · θ S^k X) = Z(S^k Y · θ X) for X on the links at times ≤ m, m + k + 1 < H (ym/ThetaShiftP)
    fam_hV, fam_hθ, fam_hsym, fam_hsh   the hypotheses hV, hθ, hsym, hsh of ObsForm
    fam_formErr  the Cauchy–Schwarz form on the distance sequence for O (ObsForm.obs_formErr), given |O t| ≤ 1
    fam_chain    the Cauchy–Schwarz chain Aⱼ² ≤ C₀ Aⱼ₊₁ + δ for O (ObsChain.chain_obs)
  Lean 4 core only, no axioms.
-/
import ym.ObsForm
import ym.ObsChain
import ym.ThetaShiftP

namespace FamObs

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep TorusRefl LatVars PlaqShift Open.YangMillsC.RatORing
  ThetaShiftP

theorem lowV_PL (N K m : Nat) (hm : m < K + 1) (v : Nat) (hv : LowV N (K + 1) m v) : PL N (K + 1) v := by
  obtain ⟨t, c1, c2, c3, μ, r, ht, h1, h2, h3, hμ, hr, e⟩ := hv
  rw [e]
  have ht' : t < K + 1 := Nat.lt_of_le_of_lt ht hm
  have ht2 : t < 2 * (K + 1) := Nat.lt_of_lt_of_le ht' (Nat.le.intro (show K + 1 + (K + 1) = 2 * (K + 1) by lib_nat))
  have hs : SPL (K + 1) t μ := by
    cases Nat.decEq μ 0 with
    | isTrue e0 => rw [e0]; exact spl_t _ _ ht'
    | isFalse n0 => exact spl_s _ _ _ n0 (Nat.le_of_lt ht')
  cases hs with
  | inl hp => exact Or.inl (Sides.blkOK_of_nth _ _ _ r hr ((Sides.nth_sideL _ (K + 1) t c1 c2 c3 μ ht2 h1 h2 h3 hμ).trans hp))
  | inr hl => exact Or.inr (Sides.blkOK_of_nth _ _ _ r hr ((Sides.nth_sideL _ (K + 1) t c1 c2 c3 μ ht2 h1 h2 h3 hμ).trans hl))

/-- the time-indexed observable of F₀ -/
def O (N K : Nat) (F0 : MP) (t : Nat) : MP :=
  cond (Nat.blt t (K + 1)) (sPow N K t F0) (subst (LatLim.sθL N (K + 1)) (sPow N K (2 * K + 1 - t) F0))

theorem O_lo (N K : Nat) (F0 : MP) (t : Nat) (ht : t < K + 1) : O N K F0 t = sPow N K t F0 := by
  unfold O; rw [HaarSwap.blt_t ht] <;> rfl

theorem O_hi (N K : Nat) (F0 : MP) (a b : Nat) (ha : a < K + 1) (e : a + b + 1 = 2 * K + 2) :
    O N K F0 b = subst (LatLim.sθL N (K + 1)) (sPow N K a F0) := by
  have hb : K + 1 ≤ b := by
    cases Nat.lt_or_ge b (K + 1) with
    | inl hl =>
      have s := Nat.add_le_add ha hl
      have e2 : a + 1 + (b + 1) = 2 * K + 2 + 1 := by
        rw [show a + 1 + (b + 1) = a + b + 1 + 1 by lib_nat, e]
      rw [e2, show K + 1 + (K + 1) = 2 * K + 2 by lib_nat] at s
      exact absurd s (Nat.not_succ_le_self _)
    | inr hg => exact hg
  have eab : a + b = 2 * K + 1 := Nat.succ.inj (e.trans (show 2 * K + 2 = 2 * K + 1 + 1 by lib_nat))
  unfold O
  rw [HaarSwap.blt_f hb, ← eab, LibNatSub.add_sub_r a b] <;> rfl

theorem sPow_add (N K j : Nat) (F : MP) : ∀ k, sPow N K (j + k) F = sPow N K k (sPow N K j F)
  | 0 => rfl
  | k + 1 => by
    show subst (ZShift.sS N K) (sPow N K (j + k) F) = subst (ZShift.sS N K) (sPow N K k (sPow N K j F))
    rw [sPow_add N K j F k]

theorem sPow_mul (N K : Nat) (A B : MP) : ∀ k, PEq (sPow N K k (mpMul A B)) (mpMul (sPow N K k A) (sPow N K k B))
  | 0 => fun _ => rfl
  | k + 1 => SwapVal.peq_trans (ThetaVal.subst_peq _ _ _ (sPow_mul N K A B k)) (subst_mul _ _ _)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem zsPow (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (X : MP) (N : Nat) :
    ∀ k, ZNG G h (K + 1) β (sPow G.N K k X) N = ZNG G h (K + 1) β X N
  | 0 => rfl
  | k + 1 => (ZShift.zng_shift G h hh hgrp hOX K β _ N).trans (zsPow hgrp hOX K β X N k)

include hh in
/-- **moving a shift across the reflection** -/
theorem key (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat) (Y X : MP) (m k : Nat)
    (hmk : m + k + 1 < K + 1) (hX : VarsIn (LowV G.N (K + 1) m) X) :
    ZNG G h (K + 1) β (mpMul Y (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K k X))) N =
      ZNG G h (K + 1) β (mpMul (sPow G.N K k Y) (subst (LatLim.sθL G.N (K + 1)) X)) N := by
  rw [← zsPow G h hh hgrp hOX K β _ N k, zng_peq G h hh _ β _ _ (sPow_mul G.N K _ _ k) N]
  exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) (iter_theta G.N K k m X hmk hX)) N

end

theorem fam_hV (N K m0 : Nat) (F0 : MP) (hF : VarsIn (LowV N (K + 1) m0) F0) (t : Nat) (ht : t + (m0 + 1) < K + 1) :
    VarsIn (PL N (K + 1)) (O N K F0 t) := by
  have ht1 : t < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right t _) ht
  have hm : m0 + t < K + 1 := Nat.lt_of_le_of_lt (show m0 + t ≤ t + (m0 + 1) from
    Nat.le.intro (show m0 + t + 1 = t + (m0 + 1) by lib_nat)) ht
  have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  rw [O_lo N K F0 t ht1]
  have hv := vars_sPow N K t m0 F0 (Nat.lt_of_lt_of_le hm hK2) hF
  exact fun t' ht' u hu => lowV_PL N K (m0 + t) hm u (hv t' ht' u hu)

theorem fam_hθ (N K m0 : Nat) (F0 : MP) (a b : Nat) (ha : a + (m0 + 1) < K + 1) (e : a + b + 1 = 2 * K + 2) :
    PEq (subst (LatLim.sθL N (K + 1)) (O N K F0 a)) (O N K F0 b) := by
  have ha1 : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a _) ha
  rw [O_lo N K F0 a ha1, O_hi N K F0 a b ha1 e]
  exact fun _ => rfl

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem fam_hsym (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N m0 : Nat) (F0 : MP)
    (hF : VarsIn (LowV G.N (K + 1) m0) F0) (a1 a2 b1 b2 k : Nat) (hk : a1 + k = a2) (ha2 : a2 + (m0 + 1) < K + 1)
    (e1 : a1 + b1 + 1 = 2 * K + 2) (e2 : a2 + b2 + 1 = 2 * K + 2) :
    ZNG G h (K + 1) β (mpMul (O G.N K F0 a1) (O G.N K F0 b2)) N =
      ZNG G h (K + 1) β (mpMul (O G.N K F0 a2) (O G.N K F0 b1)) N := by
  have ha2' : a2 < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a2 _) ha2
  have ha1 : a1 < K + 1 := Nat.lt_of_le_of_lt (hk ▸ Nat.le_add_right a1 k) ha2'
  have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  have hmk : m0 + a1 + k + 1 < K + 1 := by
    rw [show m0 + a1 + k + 1 = a1 + k + (m0 + 1) by lib_nat, hk]; exact ha2
  have hm1 : m0 + a1 < 2 * K + 2 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hmk)) hK2
  rw [O_lo G.N K F0 a1 ha1, O_hi G.N K F0 a2 b2 ha2' e2, O_lo G.N K F0 a2 ha2', O_hi G.N K F0 a1 b1 ha1 e1, ← hk,
    sPow_add G.N K a1 F0 k]
  exact key G h hh hgrp hOX K β N _ _ (m0 + a1) k hmk (vars_sPow G.N K a1 m0 F0 hm1 hF)

include hh in
theorem fam_hsh (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N m0 : Nat) (F0 : MP)
    (hF : VarsIn (LowV G.N (K + 1) m0) F0) (s k j i : Nat) (hs : s + k + (m0 + 1) < K + 1)
    (hj : j + k + (m0 + 1) < K + 1) (e : i + (j + k) + 1 = 2 * K + 2) :
    ZNG G h (K + 1) β (mpMul (O G.N K F0 s) (O G.N K F0 i)) N =
      ZNG G h (K + 1) β (mpMul (O G.N K F0 (s + k)) (O G.N K F0 (i + k))) N := by
  have hsk : s + k < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hs
  have hs1 : s < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsk
  have hjk : j + k < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj
  have hj1 : j < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hjk
  have e1 : (j + k) + i + 1 = 2 * K + 2 := (show j + k + i + 1 = i + (j + k) + 1 by lib_nat).trans e
  have e2 : j + (i + k) + 1 = 2 * K + 2 := (show j + (i + k) + 1 = i + (j + k) + 1 by lib_nat).trans e
  have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  have hmk : m0 + j + k + 1 < K + 1 := by
    rw [show m0 + j + k + 1 = j + k + (m0 + 1) by lib_nat]; exact hj
  have hm1 : m0 + j < 2 * K + 2 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hmk)) hK2
  rw [O_lo G.N K F0 s hs1, O_hi G.N K F0 (j + k) i hjk e1, O_lo G.N K F0 (s + k) hsk, O_hi G.N K F0 j (i + k) hj1 e2,
    sPow_add G.N K j F0 k, sPow_add G.N K s F0 k]
  exact key G h hh hgrp hOX K β N _ _ (m0 + j) k hmk (vars_sPow G.N K j m0 F0 hm1 hF)

include hh in
/-- **the Cauchy–Schwarz form on the distance sequence for the time-indexed observable of F₀** -/
theorem fam_formErr (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N m0 : Nat) (F0 : MP) (hF : VarsIn (LowV G.N (K + 1) m0) F0)
    (hB : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O G.N K F0 t))
    (a k m : Nat) (ha : a + k + k + (m0 + 1) < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2) :
    CSErrQ.FormErr (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 (m + k + k))) N)
      (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 (m + k))) N)
      (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 m)) N) (LatLimU.TN (K + 1) β N) :=
  ObsForm.obs_formErr G h hh hgrp hOX hN K β hβ N (O G.N K F0) (m0 + 1)
    (fun t ht => fam_hV G.N K m0 F0 hF t ht)
    (fun a b ha e => fam_hθ G.N K m0 F0 a b ha e) hB
    (fun a1 a2 b1 b2 k hk ha2 e1 e2 => fam_hsym G h hh hgrp hOX K β N m0 F0 hF a1 a2 b1 b2 k hk ha2 e1 e2)
    (fun s k j i hs hj e => fam_hsh G h hh hgrp hOX K β N m0 F0 hF s k j i hs hj e) a k m ha e

include hh in
/-- **the Cauchy–Schwarz chain for the time-indexed observable of F₀**: Aⱼ² ≤ C₀ Aⱼ₊₁ + δ -/
theorem fam_chain (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N m0 : Nat) (F0 : MP) (hF : VarsIn (LowV G.N (K + 1) m0) F0)
    (hB : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O G.N K F0 t))
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (u : Nat → Nat) (h0 : u 0 + 1 = b)
    (n : Nat) (hu : ∀ j, j < n → u (j + 1) + (CSGap.ee j + 1) = u j)
    (E M : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (LatLimU.TN (K + 1) β N) E)
    (hM : ∀ j, j < n → ratO.le (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 (u j))) N) M)
    (j : Nat) (hjn : j < n) (hj : a + (CSGap.ee j + 1) + (CSGap.ee j + 1) + (m0 + 1) < K + 1) :
    ratO.le
      (ratR.mul (ratR.add (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 (u j))) N) (ratR.add E E))
        (ratR.add (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 (u j))) N) (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 b)) N) (ratR.add E E))
          (ratR.add (ZNG G h (K + 1) β (mpMul (O G.N K F0 a) (O G.N K F0 (u (j + 1)))) N) (ratR.add E E)))
        (ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E))) :=
  ObsChain.chain_obs (fun s t => ZNG G h (K + 1) β (mpMul (O G.N K F0 s) (O G.N K F0 t)) N) (LatLimU.TN (K + 1) β N) K (m0 + 1)
    (fun a k m ha e => fam_formErr G h hh hgrp hOX hN K β hβ N m0 F0 hF hB a k m ha e)
    a b eab u h0 n hu E M hE hE0 hTE hM j hjn hj

end

end FamObs

#print axioms FamObs.lowV_PL
#print axioms FamObs.O_lo
#print axioms FamObs.O_hi
#print axioms FamObs.sPow_add
#print axioms FamObs.sPow_mul
#print axioms FamObs.zsPow
#print axioms FamObs.key
#print axioms FamObs.fam_hV
#print axioms FamObs.fam_hθ
#print axioms FamObs.fam_hsym
#print axioms FamObs.fam_hsh
#print axioms FamObs.fam_formErr
#print axioms FamObs.fam_chain
