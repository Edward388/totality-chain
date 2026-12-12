/-
  ym/CSErr — T45C-g5 step 6c: the iterated Cauchy–Schwarz bound with additive errors and the gap step, in an
  ordered ring (pure algebra; at a fixed truncation order the Cauchy–Schwarz inequalities and the clustering bound
  hold only up to errors δ).  For a chain a₀, a₁, … (aⱼ = c(2ʲ) on the lattice) with 0 ≤ c₀ ≤ B, aⱼ ≤ B,
  0 ≤ δ ≤ 1 and aⱼ² ≤ c₀ aⱼ₊₁ + δ:
      a₀^{2ᵏ} ≤ c₀^{2ᵏ−1} aₖ + δ Wₖ        (Wₖ depends only on B and k).
  With clustering a_{k+1} ≤ D u^{2^{k+1}} + δ and the margin u D ≤ 2^{k+1} e, the assumption a₀ ≥ u c₀ + e forces
  e^{2^{k+1}} ≤ δ (W_{k+1} + B^{2^{k+1}−1}): for δ small this is impossible, so a₀ ≤ u c₀ + e.
    natR_nn      0 ≤ n
    bern2        x^{n+2} + (n+2) x^{n+1} e + e^{n+2} ≤ (x + e)^{n+2}   (x, e ≥ 0)
    gap_step     L ≤ (n+2) e, x + e ≤ c, c^{n+2} ≤ x^{n+1} L + E ⇒ e^{n+2} ≤ E
    wErr, wErr_nn   the error weights Wₖ ≥ 0
    cs_iter_err  the iterated bound above
    gap_err      the combination with clustering
  Lean 4 core only, no axioms.
-/
import ym.CSGap
import ym.GapWilsonLim

namespace CSErr

open YMChain LinkIntegral Indep CSGap

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem natR_nn (h1 : O.le K.zero K.one) : ∀ n, O.le K.zero (natR K n)
  | 0 => O.le_refl _
  | n + 1 => TMZ.nn_add K O _ _ (natR_nn h1 n) h1

/-- **binomial lower bound** -/
theorem bern2 (h1 : O.le K.zero K.one) (x e : R) (hx : O.le K.zero x) (he : O.le K.zero e) : ∀ n,
    O.le (K.add (K.add (pwR K x (n + 2)) (K.mul (natR K (n + 2)) (K.mul (pwR K x (n + 1)) e))) (pwR K e (n + 2)))
      (pwR K (K.add x e) (n + 2))
  | 0 => by
    show O.le (K.add (K.add (K.mul (K.mul K.one x) x) (K.mul (K.add (K.add K.zero K.one) K.one) (K.mul (K.mul K.one x) e)))
      (K.mul (K.mul K.one e) e)) (K.mul (K.mul K.one (K.add x e)) (K.add x e))
    exact RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero))
  | n + 1 => by
    have ih := bern2 h1 x e hx he n
    change O.le (K.add (K.add (K.mul (pwR K x (n + 1)) x) (K.mul (natR K (n + 2)) (K.mul (pwR K x (n + 1)) e)))
      (pwR K e (n + 2))) (pwR K (K.add x e) (n + 2)) at ih
    have hb : O.le K.zero (K.add x e) := TMZ.nn_add K O _ _ hx he
    have hm := natR_nn K O h1 (n + 2)
    have hp := GapWilsonLim.pw_nnG K O h1 x hx (n + 1)
    have hpe := GapWilsonLim.pw_nnG K O h1 e he (n + 2)
    have d := TMZ.nn_sub_of_le K O _ _ ih
    show O.le (K.add (K.add (K.mul (K.mul (pwR K x (n + 1)) x) x)
      (K.mul (K.add (natR K (n + 2)) K.one) (K.mul (K.mul (pwR K x (n + 1)) x) e))) (K.mul (pwR K e (n + 2)) e))
      (K.mul (pwR K (K.add x e) (n + 2)) (K.add x e))
    refine RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ ?_ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _
      (O.mul_nonneg _ _ d hb) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hm hp) he) he)) (O.mul_nonneg _ _ hpe hx)))
    generalize pwR K x (n + 1) = p
    generalize pwR K e (n + 2) = s
    generalize pwR K (K.add x e) (n + 2) = q
    generalize natR K (n + 2) = m
    lib_ring

/-- **the gap step** -/
theorem gap_step (h1 : O.le K.zero K.one) (x e c L E : R) (n : Nat) (hx : O.le K.zero x) (he : O.le K.zero e)
    (hL : O.le L (K.mul (natR K (n + 2)) e)) (hc : O.le (K.add x e) c)
    (hit : O.le (pwR K c (n + 2)) (K.add (K.mul (pwR K x (n + 1)) L) E)) :
    O.le (pwR K e (n + 2)) E := by
  have hb : O.le K.zero (K.add x e) := TMZ.nn_add K O _ _ hx he
  have d1 := TMZ.nn_sub_of_le K O _ _ hit
  have d2 := TMZ.nn_sub_of_le K O _ _ (GapWilsonLim.pw_mono' K O h1 _ _ hb hc (n + 2))
  have d3 := TMZ.nn_sub_of_le K O _ _ (bern2 K O h1 x e hx he n)
  have d4 := GapWilsonLim.pw_nnG K O h1 x hx (n + 2)
  have d5 := O.mul_nonneg _ _ (GapWilsonLim.pw_nnG K O h1 x hx (n + 1)) (TMZ.nn_sub_of_le K O _ _ hL)
  refine RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ ?_ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _
    (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ d1 d2) d3) d4) d5))
  generalize pwR K c (n + 2) = C1
  generalize pwR K (K.add x e) (n + 2) = Bp
  generalize pwR K x (n + 2) = X2
  generalize pwR K x (n + 1) = X1
  generalize pwR K e (n + 2) = Ep
  generalize natR K (n + 2) = m
  lib_ring

/-- the error weights -/
def wErr (B : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (K.add (K.mul (pwR K B (ee k)) (pwR K B (ee k)))
      (K.mul (K.mul B (pwR K B (ee k))) (K.add (wErr B k) (wErr B k)))) (K.mul (wErr B k) (wErr B k))

theorem wErr_nn (h1 : O.le K.zero K.one) (B : R) (hB : O.le K.zero B) : ∀ k, O.le K.zero (wErr K B k)
  | 0 => O.le_refl _
  | k + 1 => by
    have ih := wErr_nn h1 B hB k
    have hQ := GapWilsonLim.pw_nnG K O h1 B hB (ee k)
    exact TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ (O.mul_nonneg _ _ hQ hQ)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ hB hQ) (TMZ.nn_add K O _ _ ih ih))) (O.mul_nonneg _ _ ih ih)

/-- **iterated Cauchy–Schwarz with errors** -/
theorem cs_iter_err (h1 : O.le K.zero K.one) (a : Nat → R) (c0 B δ : R) (h0 : O.le K.zero c0) (h0B : O.le c0 B)
    (ha0 : O.le K.zero (a 0)) (hδ : O.le K.zero δ) (hδ1 : O.le δ K.one) (Kt : Nat)
    (haB : ∀ j, j ≤ Kt → O.le (a j) B)
    (hcs : ∀ j, j < Kt → O.le (K.mul (a j) (a j)) (K.add (K.mul c0 (a (j + 1))) δ)) :
    ∀ k, k ≤ Kt → O.le (pwR K (a 0) (ee k + 1)) (K.add (K.mul (pwR K c0 (ee k)) (a k)) (K.mul δ (wErr K B k)))
  | 0, _ => by
    show O.le (K.mul K.one (a 0)) (K.add (K.mul K.one (a 0)) (K.mul δ K.zero))
    exact RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero))
  | k + 1, hk => by
    have ih := cs_iter_err h1 a c0 B δ h0 h0B ha0 hδ hδ1 Kt haB hcs k (Nat.le_of_lt hk)
    have hB : O.le K.zero B := O.le_trans _ _ _ h0 h0B
    have hP := GapWilsonLim.pw_nnG K O h1 c0 h0 (ee k)
    have hQ := GapWilsonLim.pw_nnG K O h1 B hB (ee k)
    have hQP := TMZ.nn_sub_of_le K O _ _ (GapWilsonLim.pw_mono' K O h1 c0 B h0 h0B (ee k))
    have hW := wErr_nn K O h1 B hB k
    have hA : O.le K.zero (pwR K (a 0) (ee k + 1)) := GapWilsonLim.pw_nnG K O h1 _ ha0 _
    have s1 := CSGap.sq_mono K O _ _ hA ih
    have hc := TMZ.nn_sub_of_le K O _ _ (hcs k hk)
    have haBk := TMZ.nn_sub_of_le K O _ _ (haB k (Nat.le_of_lt hk))
    have hδ' := TMZ.nn_sub_of_le K O _ _ hδ1
    rw [ee_succ, GKS.pwR_add]
    have e2 : pwR K c0 (ee (k + 1)) = K.mul (K.mul (pwR K c0 (ee k)) (pwR K c0 (ee k))) c0 := by
      show K.mul (pwR K c0 (ee k + ee k)) c0 = _
      rw [GKS.pwR_add]
    rw [e2]
    refine O.le_trans _ _ _ s1 (RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ ?_ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _
      (TMZ.nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hP hP) hc)
        (O.mul_nonneg _ _ hδ (O.mul_nonneg _ _ hQP (TMZ.nn_add K O _ _ hQ hP))))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ hδ (TMZ.nn_add K O _ _ hW hW))
        (TMZ.nn_add K O _ _ (O.mul_nonneg _ _ hP haBk) (O.mul_nonneg _ _ hQP hB))))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ hδ hδ') (O.mul_nonneg _ _ hW hW)))))
    rw [show wErr K B (k + 1) = K.add (K.add (K.mul (pwR K B (ee k)) (pwR K B (ee k)))
      (K.mul (K.mul B (pwR K B (ee k))) (K.add (wErr K B k) (wErr K B k)))) (K.mul (wErr K B k) (wErr K B k)) from rfl]
    generalize pwR K c0 (ee k) = P
    generalize pwR K B (ee k) = Q
    generalize wErr K B k = W
    generalize a k = ak
    generalize a (k + 1) = ak1
    lib_ring

/-- **the gap from the iterated bound and clustering** -/
theorem gap_err (h1 : O.le K.zero K.one) (a : Nat → R) (c0 B δ u D e : R) (k : Nat) (h0 : O.le K.zero c0)
    (h0B : O.le c0 B) (ha0 : O.le K.zero (a 0)) (hδ : O.le K.zero δ) (hδ1 : O.le δ K.one)
    (haB : ∀ j, j ≤ k + 1 → O.le (a j) B)
    (hcs : ∀ j, j < k + 1 → O.le (K.mul (a j) (a j)) (K.add (K.mul c0 (a (j + 1))) δ))
    (hu : O.le K.zero u) (he : O.le K.zero e)
    (hcl : O.le (a (k + 1)) (K.add (K.mul D (pwR K u (ee (k + 1) + 1))) δ))
    (hL : O.le (K.mul u D) (K.mul (natR K (ee k + ee k + 2)) e))
    (hc : O.le (K.add (K.mul u c0) e) (a 0)) :
    O.le (pwR K e (ee k + ee k + 2)) (K.mul δ (K.add (wErr K B (k + 1)) (pwR K B (ee (k + 1))))) := by
  have it := cs_iter_err K O h1 a c0 B δ h0 h0B ha0 hδ hδ1 (k + 1) haB hcs (k + 1) (Nat.le_refl _)
  have hP := GapWilsonLim.pw_nnG K O h1 c0 h0 (ee (k + 1))
  have d1 := TMZ.nn_sub_of_le K O _ _ it
  have d2 := TMZ.nn_sub_of_le K O _ _ (O.mul_le_mul_right _ _ _ hcl hP)
  have d3 := TMZ.nn_sub_of_le K O _ _ (O.mul_le_mul_right _ _ _ (GapWilsonLim.pw_mono' K O h1 c0 B h0 h0B (ee (k + 1))) hδ)
  refine gap_step K O h1 (K.mul u c0) e (a 0) (K.mul u D) _ (ee k + ee k) (O.mul_nonneg _ _ hu h0) he hL hc ?_
  change O.le (pwR K (a 0) (ee (k + 1) + 1)) (K.add (K.mul (pwR K (K.mul u c0) (ee (k + 1))) (K.mul u D))
    (K.mul δ (K.add (wErr K B (k + 1)) (pwR K B (ee (k + 1))))))
  rw [CSGap.pw_mul K u c0 (ee (k + 1))]
  refine RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ ?_ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ d1 d2) d3))
  rw [show pwR K u (ee (k + 1) + 1) = K.mul (pwR K u (ee (k + 1))) u from rfl]
  generalize pwR K (a 0) (ee (k + 1) + 1) = A0
  generalize pwR K c0 (ee (k + 1)) = P
  generalize pwR K u (ee (k + 1)) = U
  generalize pwR K B (ee (k + 1)) = Bp
  generalize wErr K B (k + 1) = W
  generalize a (k + 1) = a1
  lib_ring

end

end CSErr

#print axioms CSErr.natR_nn
#print axioms CSErr.bern2
#print axioms CSErr.gap_step
#print axioms CSErr.wErr_nn
#print axioms CSErr.cs_iter_err
#print axioms CSErr.gap_err
