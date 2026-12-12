/-
  ym/ThetaAgree — T45C-g5 step 6a-6: the one-sided torus time reflection θ (LatEv.ρL, the one of the reflection
  positivity LatSides.lat_rp) and the two-sided θ' (ThetaInv.ρL2) agree on every variable of a plane or lower link,
  so for an observable F on the plane and lower links (LatVars.PL)
      F[θ] ≡ F[θ'],   Z_N(F[θ]) = Z_N(F[θ']) = Z_N(F)      (ZRefl.zng_refl).
  This is the reflection invariance Z(θF) = Z(F) used to centre the observables in the Cauchy–Schwarz step.
    evMono_vars, evP_vars   the value of a polynomial depends only on its variables
    agree_var               ρL2 = ρL on a variable whose link has its mirror outside the lower time-like links
    agree_PL                ρL2 = ρL on the variables of the plane and lower links
    peq_agree               F[θ] ≡ F[θ'] for F on the plane and lower links
    zng_peq                 Z_N respects polynomial identity
    zng_reflL               Z_N(F[θ]) = Z_N(F) for F on the plane and lower links
  Lean 4 core only, no axioms.
-/
import ym.ZRefl
import ym.LatVars

namespace ThetaAgree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP TorusRefl SwapPair MirrorNd MirrorBs
  MirrorBsL ThetaDep ThetaEv LatEv ThetaInv

theorem evMono_vars (ρ1 ρ2 : Nat → Q) : ∀ m : List Nat, (∀ u, u ∈ m → ρ1 u = ρ2 u) → evMono ρ1 m = evMono ρ2 m
  | [], _ => rfl
  | v :: m, h => by
    show mulQ (ρ1 v) (evMono ρ1 m) = mulQ (ρ2 v) (evMono ρ2 m)
    rw [h v (List.Mem.head _), evMono_vars ρ1 ρ2 m (fun u hu => h u (List.Mem.tail _ hu))]

theorem evP_vars (P : Nat → Prop) (ρ1 ρ2 : Nat → Q) (e : ∀ u, P u → ρ1 u = ρ2 u) :
    ∀ F : MP, VarsIn P F → evP ρ1 F = evP ρ2 F
  | [], _ => rfl
  | (c, m) :: r, h => by
    show addQ (mulQ c (evMono ρ1 m)) (evP ρ1 r) = addQ (mulQ c (evMono ρ2 m)) (evP ρ2 r)
    rw [evMono_vars ρ1 ρ2 m (fun u hu => e u (h (c, m) (List.Mem.head _) u hu)),
      evP_vars P ρ1 ρ2 e r (fun t ht u hu => h t (List.Mem.tail _ ht) u hu)]

theorem ble_false_lt : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false_lt a b h)

theorem blt_false_le (b H : Nat) (h : Nat.blt b H = false) : H ≤ b :=
  Nat.le_of_lt_succ (ble_false_lt (b + 1) H h)

/-- an upper side time-like link is at time ≥ H -/
theorem sR_time (H b : Nat) (h : SideRules.sR H b 0 = true) : H ≤ b := by
  unfold SideRules.sR at h
  cases e : Nat.blt b H with
  | true => rw [e] at h; exact Bool.noConfusion h
  | false => exact blt_false_le b H e

/-- **θ and θ' agree on a variable whose mirror link is not a lower time-like link** -/
theorem agree_var (N H : Nat) (ρ : Nat → Q) (d r : Nat) (hr : r < 2 * N * N)
    (hd : ∀ b, b ∈ bsTL H → b ≠ tauL (mirrorPairs H) d) :
    ρL2 N H ρ (d * (2 * N * N) + r) = ρL N H ρ (d * (2 * N * N) + r) := by
  show ρθ N (mirrorPairs H) (bsT H ++ bsTL H) ρ (d * (2 * N * N) + r) =
    ρθ N (mirrorPairs H) (bsT H) ρ (d * (2 * N * N) + r)
  rw [ρθ_eq N _ _ (ps_ne H) ρ d r hr, ρθ_eq N _ _ (ps_ne H) ρ d r hr]
  rw [sL_app N _ (bsT H) (bsTL H) ρ, evP_subst,
    sL_fix N _ r hr (bsTL H) hd (fun v => evP ρ (ThetaDep.sL N (bsT H) v)), evP_V]

/-- a variable of a link at index ≥ nL is fixed by both reflections, and no lower time-like link is there -/
theorem far_ok (H d : Nat) (hl : LatSides.nL H ≤ d) : ∀ x, x ∈ bsTL H → x ≠ tauL (mirrorPairs H) d := by
  intro x hx ex
  rw [LatSides.tau_fix H d (LatSides.not_end_ge H d hl)] at ex
  have h := ZRefl.bsTL_lt H x hx
  rw [ex] at h
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hl)

/-- **θ and θ' agree on the variables of the plane and lower links** -/
theorem agree_PL (N H : Nat) (hB : 0 < 2 * N * N) (ρ : Nat → Q) (v : Nat) (hv : LatVars.PL N H v) :
    ρL2 N H ρ v = ρL N H ρ v := by
  obtain ⟨d, r, hr, e⟩ := dec_ex (2 * N * N) hB v
  rw [e] at hv ⊢
  apply agree_var N H ρ d r hr
  cases hv with
  | inl hp =>
    cases LatSides.blk_dec _ _ d r hr hp with
    | inl hl => rw [LatSides.len_side] at hl; exact far_ok H d hl
    | inr hn =>
      have hdl := LatSides.nth_lt _ d hn
      rw [LatSides.len_side] at hdl
      obtain ⟨t, c1, c2, c3, μ, ht, h1, h2, h3, hμ, ed⟩ := LatSides.idx_ex H d hdl
      rw [ed] at hn ⊢
      rw [Sides.nth_sideL _ H t c1 c2 c3 μ ht h1 h2 h3 hμ] at hn
      obtain ⟨hμ0, hpl⟩ := LatSides.plane_rule H t μ hn
      rw [LatSides.tau_fix H _ (not_end_plane H t c1 c2 c3 μ hμ0 hμ hpl h1 h2 h3)]
      exact not_bsTL_space H t c1 c2 c3 μ hμ0 hμ h1 h2 h3
  | inr hq =>
    cases LatSides.blk_dec _ _ d r hr hq with
    | inl hl => rw [LatSides.len_side] at hl; exact far_ok H d hl
    | inr hn =>
      have hdl := LatSides.nth_lt _ d hn
      rw [LatSides.len_side] at hdl
      obtain ⟨t, c1, c2, c3, μ, ht, h1, h2, h3, hμ, ed⟩ := LatSides.idx_ex H d hdl
      rw [ed] at hn ⊢
      rw [Sides.nth_sideL _ H t c1 c2 c3 μ ht h1 h2 h3 hμ] at hn
      obtain ⟨b, _, hR, eb⟩ := LatSides.lower_mirror H t c1 c2 c3 μ ht h1 h2 h3 hμ hn
      rw [eb]
      intro x hx ex
      obtain ⟨a, k1', k2', k3', ha, k1, k2, k3, ea⟩ := bsTL_rep H x hx
      rw [ea] at ex
      have ii := idxL_inj H a k1' k2' k3' 0 b c1 c2 c3 μ k1 k2 k3 four_pos h1 h2 h3 hμ ex
      rw [← ii.2.2.2.2] at hR
      have hHb := sR_time H b hR
      rw [← ii.1] at hHb
      exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha hHb)

/-- **F[θ] ≡ F[θ'] for F on the plane and lower links** -/
theorem peq_agree (N H : Nat) (hB : 0 < 2 * N * N) (F : MP) (hF : VarsIn (LatVars.PL N H) F) :
    PEq (subst (sθ N (mirrorPairs H) (bsT H)) F) (subst (ZRefl.sR2 N H) F) := fun ρ => by
  rw [evP_subst, evP_subst]
  exact (evP_vars (LatVars.PL N H) (ρL2 N H ρ) (ρL N H ρ) (agree_PL N H hB ρ) F hF).symm

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- Z_N respects polynomial identity -/
theorem zng_peq (H : Nat) (β : Q) (A B : MP) (e : PEq A B) (N : Nat) : ZNG G h H β A N = ZNG G h H β B N := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H (mpMul A (mpPow (wilsonSumG G H) j))) =
    mulQ _ (integG G h H (mpMul B (mpPow (wilsonSumG G H) j)))
  have pe : PEq (mpMul A (mpPow (wilsonSumG G H) j)) (mpMul B (mpPow (wilsonSumG G H) j)) := fun ρ => by
    rw [evP_mul, evP_mul, e ρ]
  rw [integG_eq, integG_eq, integN_peq G h hh _ _ _ pe]

include hh in
/-- **Z_N(F[θ]) = Z_N(F) for F on the plane and lower links** -/
theorem zng_reflL (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (F : MP) (hF : VarsIn (LatVars.PL G.N H) F) (N : Nat) :
    ZNG G h H β (subst (sθ G.N (mirrorPairs H) (bsT H)) F) N = ZNG G h H β F N := by
  rw [zng_peq G h hh H β _ _ (peq_agree G.N H hB F hF) N]
  exact ZRefl.zng_refl G h hh hgrp hOX H β F N

end

end ThetaAgree

#print axioms ThetaAgree.evMono_vars
#print axioms ThetaAgree.evP_vars
#print axioms ThetaAgree.ble_false_lt
#print axioms ThetaAgree.blt_false_le
#print axioms ThetaAgree.sR_time
#print axioms ThetaAgree.agree_var
#print axioms ThetaAgree.far_ok
#print axioms ThetaAgree.agree_PL
#print axioms ThetaAgree.peq_agree
#print axioms ThetaAgree.zng_peq
#print axioms ThetaAgree.zng_reflL
