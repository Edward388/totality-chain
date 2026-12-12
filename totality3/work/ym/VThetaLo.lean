/-
  ym/VThetaLo — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e3): the plain theta window sum is almost nonnegative.
  With h_m(d) = (m² − d²)·Q^{d²}, W = [2N,N]_{Q²}, w_d = [2N,N+d]_{Q²} and H_m(d) = (m² + d²)·Q^{d²}:
      theta_lo   W·S_N(h_m) ≥ −2·Σ_{d<N} (W − w_{d+1})·H_m(d+1)
  because S_N(w·h_m) is the weighted full sum of FullLink (≥ 0 by MomAlpha.full_w) and VThetaErr.sm_bnd bounds the
  difference; the defects W − w_{d+1} are ≥ 0 by QBinomBd.central_hi.
  Lean 4 core only, no axioms.
-/
import ym.VThetaErr
import ym.FullLink

namespace VThetaLo

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem split_le (m N : Nat) (h : Nat.le m N) : ∃ u, N = m + u := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨u, e⟩ := ih
    exact ⟨u + 1, by rw [e]; rfl⟩

theorem le_of_sub_nn (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have := O.add_le_add _ _ _ _ h (O.le_refl a)
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))

theorem Sm_ext (f g : Nat → R) (hfg : ∀ d, f d = g d) (σ : Nat) : AltSplit.Sm K f σ = AltSplit.Sm K g σ := by
  unfold AltSplit.Sm
  rw [hfg 0, sumN_ext K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1)))
    (fun d => K.mul (AltSplit.sgn K (d + 1)) (g (d + 1)))
    (fun d => by show K.mul (AltSplit.sgn K (d + 1)) (f (d + 1)) = K.mul (AltSplit.sgn K (d + 1)) (g (d + 1)); rw [hfg (d + 1)]) σ]

/-- h_m(d) = (m² − d²)·Q^{d²} -/
def hm (Q m : R) (d : Nat) : R := K.mul (K.add (K.mul m m) (K.neg (K.mul (cN K d) (cN K d)))) (pwR K Q (d * d))

/-- H_m(d) = (m² + d²)·Q^{d²} -/
def Hm (Q m : R) (d : Nat) : R := K.mul (K.add (K.mul m m) (K.mul (cN K d) (cN K d))) (pwR K Q (d * d))

/-- w_d = [2N, N+d]_{Q²} -/
def wN (Q : R) (N d : Nat) : R := QBinom.G K (K.mul Q Q) (2 * N) (N + d)

theorem h_abs (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : R) (d : Nat) :
    O.le (K.neg (Hm K Q m d)) (hm K Q m d) ∧ O.le (hm K Q m d) (Hm K Q m d) ∧ O.le K.zero (Hm K Q m d) := by
  unfold hm Hm
  have P := ThetaDup5.pw_nn K O Q hQ0 h1 (d * d)
  have mm := QuatUnit.sq_nn K O m
  have cc := QuatUnit.sq_nn K O (cN K d)
  refine ⟨?_, ?_, O.mul_nonneg _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ mm cc)) P⟩
  · apply le_of_sub_nn K O
    have := O.mul_nonneg _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ mm mm)) P
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))
  · apply le_of_sub_nn K O
    have := O.mul_nonneg _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ cc cc)) P
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))

/-- **plain theta window sum, lower bound** -/
theorem theta_lo (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hQ0 : O.le K.zero Q) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one)
    (N : Nat) (m : R) :
    O.le (K.neg (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (K.add (wN K Q N 0) (K.neg (wN K Q N (d + 1)))) (Hm K Q m (d + 1))) N)))
      (K.mul (wN K Q N 0) (AltSplit.Sm K (hm K Q m) N)) := by
  have hpt : ∀ d, FullLink.fM K (prodC K (aQ K Q) N) N m d = K.mul (wN K Q N d) (hm K Q m d) := by
    intro d
    unfold FullLink.fM wN hm
    rw [TripleA.cext K O F h10 Q hQ N d]
    lib_ring
  have pos : O.le K.zero (AltSplit.Sm K (fun d => K.mul (wN K Q N d) (hm K Q m d)) N) := by
    rw [← Sm_ext K (FullLink.fM K (prodC K (aQ K Q) N) N m) (fun d => K.mul (wN K Q N d) (hm K Q m d)) hpt N, FullLink.SN_full K O F h1 h10 Q hQ hq0 hq1 hqne N m]
    exact MomAlpha.full_w K O h1 Q hQ0 N m
  have hwl : ∀ d, d < N → O.le K.zero (K.add (wN K Q N 0) (K.neg (wN K Q N (d + 1)))) := by
    intro d hd
    obtain ⟨u, e⟩ := split_le (d + 1) N hd
    subst e
    unfold wN
    exact (VThetaErr.wt_gap K O F h1 h10 (K.mul Q Q) hq0 hq1 hqne (d + 1) u).1
  have b : O.le (K.neg (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (K.add (wN K Q N 0) (K.neg (wN K Q N (d + 1)))) (Hm K Q m (d + 1))) N)))
      (K.add (K.mul (wN K Q N 0) (AltSplit.Sm K (hm K Q m) N))
        (K.neg (AltSplit.Sm K (fun d => K.mul (wN K Q N d) (hm K Q m d)) N))) := (VThetaErr.sm_bnd K O (wN K Q N 0) (wN K Q N) (hm K Q m) (fun d => K.add (wN K Q N 0) (K.neg (wN K Q N d)))
    (Hm K Q m) rfl N hwl (fun d _ => O.le_refl _) (fun d _ => (h_abs K O h1 Q hQ0 m (d + 1)).1)
    (fun d _ => (h_abs K O h1 Q hQ0 m (d + 1)).2.1) (fun d _ => (h_abs K O h1 Q hQ0 m (d + 1)).2.2)).1
  have s := O.add_le_add _ _ _ _ b pos
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))

end VThetaLo

#print axioms VThetaLo.split_le
#print axioms VThetaLo.le_of_sub_nn
#print axioms VThetaLo.Sm_ext
#print axioms VThetaLo.h_abs
#print axioms VThetaLo.theta_lo
