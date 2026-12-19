/-
  lib/DobDecay.lean — T46 shared library: exponential decay of correlations at weak interaction, with constants that do not
  depend on the number of sites (lib/DobCov, lib/DobPair).
    r            a function on the sites with r_i ≤ r_j + 1 for interacting sites, r = R on the support of f and r = 0 on the
                 support of g; for example r = R - (distance from the support of f), cut off at 0
    prof         the profile U q^(r_j) satisfies the hypothesis of lib/DobCov for q^R f when W G + b q U ≤ W U
    decay_up, decay_lo   q^R [Z Σ π g f - (Σ π g)(Σ π f)] is at most Z (Σ π g) U Σ κ in absolute value
    cnt_symm     symmetry of the neighbour relation of a list of edges
    pair_decay   the same for the Gibbs weight of a pair interaction, if D e (2 a + e) < (a + e)^2 and
                 (a + e)^2 G + D e (2 a + e) q U ≤ (a + e)^2 U
    decay_check  these conditions hold for D = 8, a = 40, e = 1, G = 1 with q = 2, U = 5
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobCov

namespace LibDobDecay
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd LibDobEq LibDobPair LibDobCov

theorem pow_le (q : Nat) (hq : 1 ≤ q) (m n : Nat) (h : m ≤ n) : q ^ m ≤ q ^ n := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  clear hk h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) hq))

section General
variable (W : Nat) (C : Nat → Nat → Nat) (N : Nat) (r : Nat → Nat) (R q U G b : Nat) (d : Nat → Nat) (hq : 1 ≤ q)
  (hr : ∀ j i, i < N + 1 → C j i = 0 ∨ r i ≤ r j + 1) (hd : ∀ j, d j = 0 ∨ (d j ≤ G ∧ r j = R))
  (hrow : ∀ j, j < N + 1 → sg (fun i => C j i) (N + 1) ≤ b) (hU : W * G + b * q * U ≤ W * U)

include hq hr hd hrow hU in
/-- **An exponentially decaying profile.** -/
theorem prof (j : Nat) (hj : j < N + 1) : W * (q ^ R * d j) + sg (fun i => C j i * (U * q ^ r i)) (N + 1) ≤ W * (U * q ^ r j) := by
  have s1 : sg (fun i => C j i * (U * q ^ r i)) (N + 1) ≤ b * q * U * q ^ r j := by
    refine Nat.le_trans (sg_le_lt _ (fun i => (U * (q ^ r j * q)) * C j i) _ (fun i hi => ?_)) ?_
    · cases hr j i hi with
      | inl h => rw [h, Nat.zero_mul]; exact Nat.zero_le _
      | inr h =>
        refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (C j i)) (Nat.mul_le_mul (Nat.le_refl U) (pow_le q hq _ _ h))) (Nat.le_of_eq ?_)
        exact Nat.mul_comm _ _
    · rw [sg_mul]
      refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (hrow j hj)) (Nat.le_of_eq ?_)
      generalize q ^ r j = x; lib_nat
  have s2 : W * (q ^ R * d j) ≤ W * G * q ^ r j := by
    cases hd j with
    | inl h => rw [h]; exact Nat.zero_le _
    | inr h =>
      rw [h.2]
      refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl W) (Nat.mul_le_mul (Nat.le_refl _) h.1)) (Nat.le_of_eq ?_)
      generalize q ^ R = x; lib_nat
  refine Nat.le_trans (Nat.add_le_add s2 s1) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul hU (Nat.le_refl (q ^ r j))) (Nat.le_of_eq ?_)))
  · generalize q ^ r j = x; lib_nat
  · generalize q ^ r j = x; lib_nat

variable {X : Type} (l : List X) (x0 : X) (p : List X → Nat → X → Nat) (hW : ∀ s i, sum natS (p s i) l = W) (κ : Nat → Nat)
  (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i)) (f : List X → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j)
  (a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (haW : a < W) (hpos : 0 < N * W + a) (π g : List X → Nat) (hb : Bal x0 p (N + 1) π)
  (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s) (hκ : ∀ i, κ i = 0 ∨ r i = 0)

include hκ in
theorem kap_sum (L : Nat) : sg (fun i => κ i * (U * q ^ r i)) L ≤ U * sg κ L := by
  rw [← sg_mul]
  refine sg_le _ _ (fun i => ?_) L
  cases hκ i with
  | inl h => rw [h, Nat.zero_mul]; exact Nat.zero_le _
  | inr h => rw [h]; exact Nat.le_of_eq (show κ i * (U * 1) = U * κ i by lib_nat)

theorem scale (c : Nat) (w f : List X → Nat) (m : List (List X)) : sum natS (fun s => w s * (c * f s)) m = c * sum natS (fun s => w s * f s) m :=
  (sum_ext natS _ (fun s => c * (w s * f s)) (fun s => by generalize w s = x; generalize f s = y; lib_nat) m).trans (c_sum c _ m)

theorem osc_scale (c : Nat) {f : List X → Nat} {d : Nat → Nat} (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (j : Nat) (s s' : List X) (h : Df j s s') :
    c * f s ≤ c * f s' + c * d j := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl c) (hf j s s' h)) (Nat.le_of_eq (Nat.left_distrib _ _ _))

include hq hr hd hrow hU hW hC hf ha haW hpos hb hg hκ in
/-- **Exponential decay of correlations, from above.** -/
theorem decay_up : q ^ R * (sum natS π (cfg l (N + 1)) * sum natS (fun s => π s * g s * f s) (cfg l (N + 1)))
    ≤ q ^ R * (sum natS (fun s => π s * g s) (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1)))
      + sum natS π (cfg l (N + 1)) * (sum natS (fun s => π s * g s) (cfg l (N + 1)) * (U * sg κ (N + 1))) := by
  have t := cov_up l x0 p W hW κ N C hC (fun s => q ^ R * f s) (fun j => q ^ R * d j) (osc_scale (q ^ R) hf) a ha (fun j => U * q ^ r j)
    (prof W C N r R q U G b d hq hr hd hrow hU) haW hpos π g hb hg
  rw [scale (q ^ R) (fun s => π s * g s) f, scale (q ^ R) π f] at t
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_trans (Nat.add_le_add (Nat.le_of_eq ?_) (Nat.le_refl _)) (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _) (kap_sum r q U κ hκ (N + 1)))))))
  · generalize q ^ R = x; generalize sum natS π (cfg l (N + 1)) = y; generalize sum natS (fun s => π s * g s * f s) (cfg l (N + 1)) = z; lib_nat
  · generalize q ^ R = x; generalize sum natS (fun s => π s * g s) (cfg l (N + 1)) = y; generalize sum natS (fun s => π s * f s) (cfg l (N + 1)) = z; lib_nat

include hq hr hd hrow hU hW hC hf ha haW hpos hb hg hκ in
/-- **Exponential decay of correlations, from below.** -/
theorem decay_lo : q ^ R * (sum natS (fun s => π s * g s) (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1)))
    ≤ q ^ R * (sum natS π (cfg l (N + 1)) * sum natS (fun s => π s * g s * f s) (cfg l (N + 1)))
      + sum natS π (cfg l (N + 1)) * (sum natS (fun s => π s * g s) (cfg l (N + 1)) * (U * sg κ (N + 1))) := by
  have t := cov_lo l x0 p W hW κ N C hC (fun s => q ^ R * f s) (fun j => q ^ R * d j) (osc_scale (q ^ R) hf) a ha (fun j => U * q ^ r j)
    (prof W C N r R q U G b d hq hr hd hrow hU) haW hpos π g hb hg
  rw [scale (q ^ R) (fun s => π s * g s) f, scale (q ^ R) π f] at t
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_trans (Nat.add_le_add (Nat.le_of_eq ?_) (Nat.le_refl _)) (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _) (kap_sum r q U κ hκ (N + 1)))))))
  · generalize q ^ R = x; generalize sum natS (fun s => π s * g s) (cfg l (N + 1)) = y; generalize sum natS (fun s => π s * f s) (cfg l (N + 1)) = z; lib_nat
  · generalize q ^ R = x; generalize sum natS π (cfg l (N + 1)) = y; generalize sum natS (fun s => π s * g s * f s) (cfg l (N + 1)) = z; lib_nat

end General

/-! ## Pair interactions -/

theorem cnt_symm (i j : Nat) : ∀ E, NL E → cnt j (nbE i E) = cnt i (nbE j E)
  | [], _ => rfl
  | (u, v) :: E, h => by
    have ih := cnt_symm i j E h.2
    rcases cases3 i u v h.1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rcases cases3 j u v h.1 with ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨p', q'⟩ <;>
      simp only [nbE, p, q, p', q', cnt] <;> first | exact ih | (rw [ih]; exact Nat.zero_add _) | (rw [ih]; exact (Nat.zero_add _).symm) | rw [ih]

theorem cnt_edge (r : Nat → Nat) (i j : Nat) : ∀ E, NL E → (∀ u v, (u, v) ∈ E → r u ≤ r v + 1 ∧ r v ≤ r u + 1) →
    cnt j (nbE i E) = 0 ∨ r i ≤ r j + 1
  | [], _, _ => Or.inl rfl
  | (u, v) :: E, h, e => by
    cases cnt_edge r i j E h.2 (fun u v m => e u v (List.Mem.tail _ m)) with
    | inr t => exact Or.inr t
    | inl ih =>
      have e0 := e u v (List.Mem.head _)
      rcases cases3 i u v h.1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · simp only [nbE, p, q]; exact Or.inl ih
      · cases dl_or j u with
        | inl z => simp only [nbE, p, q, cnt, z]; exact Or.inl ((Nat.zero_add _).trans ih)
        | inr z => rw [← dl_eq i v q, ← dl_eq j u z]; exact Or.inr e0.2
      · cases dl_or j v with
        | inl z => simp only [nbE, p, cnt, z]; exact Or.inl ((Nat.zero_add _).trans ih)
        | inr z => rw [← dl_eq i u p, ← dl_eq j v z]; exact Or.inr e0.1

section Pair
variable {X : Type} (l : List X) (x0 : X) (φ : X → X → Nat) (nb : Nat → List Nat) (F a e D : Nat) (E : List (Nat × Nat)) (hE : NL E)
  (hs : ∀ x y, φ x y = φ y x) (h1 : ∀ x b, 1 ≤ φ x b) (hF : ∀ x b, φ x b ≤ F) (hl : 0 < l.length) (hD : ∀ i, (nb i).length = D)
  (hn : ∀ j i, cnt j (nb i) ≤ 1) (ha : 0 < a) (hφ : ∀ x x' b, a * φ x b ≤ (a + e) * φ x' b)
  (N : Nat) (hN : 0 < N) (hnb : ∀ i, i < N + 1 → nb i = nbE i E)
  (f g : List X → Nat) (d κ r : Nat → Nat) (R q U G : Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (hq : 1 ≤ q)
  (hr : ∀ u v, (u, v) ∈ E → r u ≤ r v + 1 ∧ r v ≤ r u + 1) (hd : ∀ j, d j = 0 ∨ (d j ≤ G ∧ r j = R))
  (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s) (hκ : ∀ i, κ i = 0 ∨ r i = 0)
  (hw : D * (e * (2 * a + e)) < (a + e) * (a + e)) (hU : (a + e) * (a + e) * G + D * (e * (2 * a + e)) * q * U ≤ (a + e) * (a + e) * U)

include hE hD hnb in
/-- The influences of one site add up to at most the Dobrushin constant. -/
theorem row (j : Nat) (hj : j < N + 1) : sg (fun i => e * (2 * a + e) * BB l F D * cnt j (nb i)) (N + 1) ≤ AA l F a e D := by
  refine Nat.le_trans (sg_le_lt _ (fun i => e * (2 * a + e) * BB l F D * cnt i (nb j)) _ (fun i hi => ?_)) ?_
  · show _ * cnt j (nb i) ≤ _ * cnt i (nb j)
    rw [hnb i hi, hnb j hj, cnt_symm i j E hE]; exact Nat.le_refl _
  · rw [sg_mul]
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (cnt_sum (N + 1) (nb j))) (Nat.le_of_eq ?_)
    rw [hD j]; exact Nat.mul_comm _ _

include hU in
theorem cond : WW l F a e D * G + AA l F a e D * q * U ≤ WW l F a e D * U := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul hU (Nat.le_refl (BB l F D))) (Nat.le_of_eq ?_))
  · show (a + e) * (a + e) * BB l F D * G + D * (e * (2 * a + e) * BB l F D) * q * U = _
    generalize BB l F D = x; lib_nat
  · show _ = (a + e) * (a + e) * BB l F D * U
    generalize BB l F D = x; lib_nat

include hE hs h1 hF hl hD hn ha hφ hN hnb hf hq hr hd hg hκ hw hU in
/-- **Exponential decay of correlations for pair interactions.** -/
theorem pair_decay :
    q ^ R * (sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * sum natS (fun s => gw2 x0 φ s E * g s * f s) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun s => gw2 x0 φ s E * g s) (cfg l (N + 1)) * sum natS (fun s => gw2 x0 φ s E * f s) (cfg l (N + 1)))
        + sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * (sum natS (fun s => gw2 x0 φ s E * g s) (cfg l (N + 1)) * (U * sg κ (N + 1))) ∧
    q ^ R * (sum natS (fun s => gw2 x0 φ s E * g s) (cfg l (N + 1)) * sum natS (fun s => gw2 x0 φ s E * f s) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * sum natS (fun s => gw2 x0 φ s E * g s * f s) (cfg l (N + 1)))
        + sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * (sum natS (fun s => gw2 x0 φ s E * g s) (cfg l (N + 1)) * (U * sg κ (N + 1))) := by
  have lt := AA_lt l F a e D hw
  have pos : 0 < N * WW l F a e D + AA l F a e D :=
    Nat.le_trans (Nat.mul_le_mul hN (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) lt)) (Nat.le_add_right _ _)
  have hr' : ∀ j i, i < N + 1 → e * (2 * a + e) * BB l F D * cnt j (nb i) = 0 ∨ r i ≤ r j + 1 := fun j i hi => by
    rw [hnb i hi]
    cases cnt_edge r i j E hE hr with
    | inl z => rw [z]; exact Or.inl rfl
    | inr z => exact Or.inr z
  exact ⟨decay_up (WW l F a e D) (fun j i => e * (2 * a + e) * BB l F D * cnt j (nb i)) N r R q U G (AA l F a e D) d hq hr' hd
      (row l nb F a e D E hE hD N hnb) (cond l F a e D q U G hU) l x0 (hb l x0 φ nb F a e D) (hb_total l x0 φ nb F a e D h1 hF hl hD) κ
      (hb_tv l x0 φ nb F a e D h1 hF hl hD hn ha hφ) f hf (AA l F a e D) (cnt_col nb (e * (2 * a + e) * BB l F D) D hD (N + 1)) lt pos
      (fun s => gw2 x0 φ s E) g (bal l x0 φ nb F a e D E hE hs (N + 1) hnb) hg hκ,
    decay_lo (WW l F a e D) (fun j i => e * (2 * a + e) * BB l F D * cnt j (nb i)) N r R q U G (AA l F a e D) d hq hr' hd
      (row l nb F a e D E hE hD N hnb) (cond l F a e D q U G hU) l x0 (hb l x0 φ nb F a e D) (hb_total l x0 φ nb F a e D h1 hF hl hD) κ
      (hb_tv l x0 φ nb F a e D h1 hF hl hD hn ha hφ) f hf (AA l F a e D) (cnt_col nb (e * (2 * a + e) * BB l F D) D hD (N + 1)) lt pos
      (fun s => gw2 x0 φ s E) g (bal l x0 φ nb F a e D E hE hs (N + 1) hnb) hg hκ⟩

end Pair

/-- **Spot check of the conditions: D = 8 neighbours, a = 40, e = 1, G = 1, with the rate 1 / q = 1 / 2 and U = 5.** -/
theorem decay_check : 8 * (1 * (2 * 40 + 1)) < (40 + 1) * (40 + 1) ∧
    (40 + 1) * (40 + 1) * 1 + 8 * (1 * (2 * 40 + 1)) * 2 * 5 ≤ (40 + 1) * (40 + 1) * 5 := by decide

end LibDobDecay

#print axioms LibDobDecay.pow_le
#print axioms LibDobDecay.prof
#print axioms LibDobDecay.kap_sum
#print axioms LibDobDecay.scale
#print axioms LibDobDecay.osc_scale
#print axioms LibDobDecay.decay_up
#print axioms LibDobDecay.decay_lo
#print axioms LibDobDecay.cnt_symm
#print axioms LibDobDecay.cnt_edge
#print axioms LibDobDecay.row
#print axioms LibDobDecay.cond
#print axioms LibDobDecay.pair_decay
#print axioms LibDobDecay.decay_check
