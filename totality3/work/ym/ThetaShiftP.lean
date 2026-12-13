/-
  ym/ThetaShiftP — T45C-g5 step g5-8: ym/ThetaShift lifted to observables and iterated.  For an observable F whose
  variables lie on links at times ≤ m of the box H = K + 1 (LowV m), with S = ZShift.sS (time translation) and
  θ = LatLim.sθL (time reflection):
      S (θ (S F)) ≡ θ F                (m + 1 < H)
      S^k (θ (S^k F)) ≡ θ F            (m + k + 1 < H)
  so the reflected-and-shifted observables of a family are shifts of each other, as needed for ym/ObsForm.
    LowV              the variables of the links at times ≤ m
    vars_sS           S maps LowV m to LowV (m + 1)
    shift_theta_shift S θ S ≡ θ
    sPow, sPow_succ', sPow_peq, vars_sPow   the iterated shift
    iter_theta        S^k θ S^k ≡ θ
  Lean 4 core only, no axioms.
-/
import ym.ThetaShift
import ym.ZShift
import ym.LatLim

namespace ThetaShiftP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep ThetaEv TorusRefl SwapPair SwapVal
  LatEv TransW

/-- the variables of the links at times ≤ m -/
def LowV (N H m : Nat) (v : Nat) : Prop :=
  ∃ t c1 c2 c3 μ r, t ≤ m ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧ μ < 4 ∧ r < 2 * N * N ∧
    v = idxL H t c1 c2 c3 μ * (2 * N * N) + r

/-- **S maps the links at times ≤ m to the links at times ≤ m + 1** -/
theorem vars_sS (N K m : Nat) (hm : m + 1 < 2 * K + 2) (v : Nat) (hv : LowV N (K + 1) m v) :
    VarsIn (LowV N (K + 1) (m + 1)) (ZShift.sS N K v) := by
  obtain ⟨t, c1, c2, c3, μ, r, ht, h1, h2, h3, hμ, hr, e⟩ := hv
  rw [e]
  show VarsIn _ (subst (sL N []) (mpV (swV (2 * N * N) (TimeShift.cyc (MirrorLink.SL (K + 1)) (2 * K + 1))
    (idxL (K + 1) t c1 c2 c3 μ * (2 * N * N) + r))))
  rw [swV_dec (2 * N * N) r hr _ (cyc_ne K), MirrorLink.shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ]
  have htK : t < 2 * K + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ht)
    (Nat.le_of_lt_succ (show m + 1 < 2 * K + 1 + 1 from hm))
  rw [ThetaShift.rho_succ _ _ htK]
  refine vars_subst _ _ _ (fun t' ht' v' hv' => ?_)
  cases ht' with
  | head =>
    cases hv' with
    | head => exact vars_mpV _ _ ⟨t + 1, c1, c2, c3, μ, r, Nat.succ_le_succ ht, h1, h2, h3, hμ, hr, rfl⟩
    | tail _ h => nomatch h
  | tail _ h => nomatch h

/-- **S θ S ≡ θ on the observables of the links at times ≤ m (m + 1 < H)** -/
theorem shift_theta_shift (N K m : Nat) (hm : m + 1 < K + 1) (F : MP) (hF : VarsIn (LowV N (K + 1) m) F) :
    PEq (subst (ZShift.sS N K) (subst (LatLim.sθL N (K + 1)) (subst (ZShift.sS N K) F)))
      (subst (LatLim.sθL N (K + 1)) F) := fun ρ => by
  rw [evP_subst, evP_subst, evP_subst, evP_subst]
  show evP (ρS N K (ρL N (K + 1) (ρS N K ρ))) F = evP (ρL N (K + 1) ρ) F
  exact ThetaAgree.evP_vars _ _ _ (fun u hu => by
    obtain ⟨t, c1, c2, c3, μ, r, ht, h1, h2, h3, hμ, hr, e⟩ := hu
    rw [e]
    exact ThetaShift.theta_shift_var N K t c1 c2 c3 μ r (Nat.lt_of_le_of_lt (Nat.succ_le_succ ht) hm) h1 h2 h3 hμ hr ρ) F hF

/-- the iterated time shift S^k -/
def sPow (N K : Nat) : Nat → MP → MP
  | 0, F => F
  | k + 1, F => subst (ZShift.sS N K) (sPow N K k F)

theorem sPow_succ' (N K : Nat) : ∀ k F, sPow N K (k + 1) F = sPow N K k (subst (ZShift.sS N K) F)
  | 0, _ => rfl
  | k + 1, F => by
    show subst (ZShift.sS N K) (sPow N K (k + 1) F) = subst (ZShift.sS N K) (sPow N K k (subst (ZShift.sS N K) F))
    rw [sPow_succ' N K k F]

theorem sPow_peq (N K : Nat) : ∀ k (A B : MP), PEq A B → PEq (sPow N K k A) (sPow N K k B)
  | 0, _, _, e => e
  | k + 1, A, B, e => ThetaVal.subst_peq _ _ _ (sPow_peq N K k A B e)

theorem vars_sPow (N K : Nat) : ∀ k m (F : MP), m + k < 2 * K + 2 → VarsIn (LowV N (K + 1) m) F →
    VarsIn (LowV N (K + 1) (m + k)) (sPow N K k F)
  | 0, _, _, _, hF => hF
  | k + 1, m, F, hk, hF => by
    have hk' : m + k + 1 < 2 * K + 2 := hk
    have ih := vars_sPow N K k m F (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hk')) hF
    exact vars_subst _ _ _ (fun t ht v hv => vars_sS N K (m + k) hk' v (ih t ht v hv))

/-- **S^k θ S^k ≡ θ on the observables of the links at times ≤ m (m + k + 1 < H)** -/
theorem iter_theta (N K : Nat) : ∀ k m (F : MP), m + k + 1 < K + 1 → VarsIn (LowV N (K + 1) m) F →
    PEq (sPow N K k (subst (LatLim.sθL N (K + 1)) (sPow N K k F))) (subst (LatLim.sθL N (K + 1)) F)
  | 0, _, _, _, _ => fun _ => rfl
  | k + 1, m, F, hk, hF => by
    have hk2 : m + k + 1 + 1 < K + 1 := hk
    have hk1 : m + k + 1 < K + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hk2)
    have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
    have hmk : m + k < 2 * K + 2 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hk1)) hK2
    have hv := vars_sPow N K k m F hmk hF
    have base := shift_theta_shift N K (m + k) hk1 (sPow N K k F) hv
    have ih := iter_theta N K k m F hk1 hF
    rw [sPow_succ' N K k]
    exact SwapVal.peq_trans (sPow_peq N K k _ _ base) ih

end ThetaShiftP

#print axioms ThetaShiftP.vars_sS
#print axioms ThetaShiftP.shift_theta_shift
#print axioms ThetaShiftP.sPow_succ'
#print axioms ThetaShiftP.sPow_peq
#print axioms ThetaShiftP.vars_sPow
#print axioms ThetaShiftP.iter_theta
