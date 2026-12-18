/-
  ym/BTail4 — T45, G56e-4b4c: the tail hypothesis HT of FJ5.b_any, hence comparison (B) for every j ≥ 1 and
  every window with 8jx ≤ 3 (x = 1 − Q², 0 < x ≤ 1/100).
  For a bad index f (z = f(f+J)x ≥ 8, 2f(f+J)²x² ≥ 1, J = j + 1) one has f ≥ 16; with τ = (f+j)x, u = fτ,
  W = Q^{2(f+J)}(1 + x), ρ = W⁴:
      T1(i + f) ≥ −SC·a₀·13u·W^{4f}·(i² + 3i + 2)ρⁱ,     W(1 + τ) ≤ 1,     W^{4f}(105u³)⁴ ≤ 768⁴,
      15 ≤ 2u,   2 ≤ 5uτ,   1 + τ ≤ 3uτ,
  and BTail3.final bounds the weighted geometric sum, so Σ_{f ≤ e < n} T1(e) ≥ −G1(0).
  Lean 4 core only, no axioms.
-/
import ym.FJ5
import ym.BTail2
import ym.BTail3

namespace BTail4

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def W (Q : R) (j f : Nat) : R := K.mul (pwR K (pwR K Q 2) (f + (j + 1))) (K.add K.one (FJ5.X K Q))

def tau (Q : R) (j f : Nat) : R := K.mul (cN K (f + j)) (FJ5.X K Q)

def uu (Q : R) (j f : Nat) : R := K.mul (cN K f) (tau K Q j f)

def Cst (Q : R) (j f : Nat) : R :=
  K.mul (K.mul (cN K 54867456000) (FJ2.a K Q j 0)) (K.mul (K.mul (cN K 13) (uu K Q j f)) (pwR K (W K Q j f) (4 * f)))

/-! ## a bad index is at least 16 -/

theorem split16 : ∀ f : Nat, (∃ d, f + d = 15) ∨ (∃ g, f = g + 16)
  | 0 => Or.inl ⟨15, rfl⟩
  | f + 1 => by
    cases split16 f with
    | inl h =>
      cases h with
      | intro d hd =>
        cases d with
        | zero =>
          have e : f = 15 := hd
          exact Or.inr ⟨0, by subst e; rfl⟩
        | succ d' => exact Or.inl ⟨d', Eq.trans (show f + 1 + d' = f + (d' + 1) by lib_nat) hd⟩
    | inr h =>
      cases h with
      | intro g hg => exact Or.inr ⟨g + 1, by subst hg; lib_nat⟩

theorem ge16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hx0 : O.le K.zero (FJ5.X K Q))
    (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (FJ5.X K Q)))))
    (j : Nat) (hj : O.le (K.mul (cN K 8) (K.mul (cN K (j + 1)) (FJ5.X K Q))) (cN K 3))
    (f : Nat) (hz : O.le (cN K 8) (FJ5.Z K Q j f)) : ∃ g, f = g + 16 := by
  cases split16 f with
  | inr h => exact h
  | inl h =>
    cases h with
    | intro d hd =>
      have cf : O.le (cN K f) (cN K 15) := by
        have c := B2Box.cN_le K O h1 f d
        rw [hd] at c; exact c
      have f0 := BDom.cnn K O h1 f
      have c15 := BDom.cnn K O h1 15
      have ff : O.le (K.mul (cN K f) (cN K f)) (K.mul (cN K 15) (cN K 15)) := BTail3.mulMono K O _ _ _ _ f0 cf c15 cf
      have Jx : O.le K.zero (K.mul (cN K (j + 1)) (FJ5.X K Q)) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) hx0
      have t1 := O.mul_nonneg _ _ (BDom.subNN K O _ _ ff) hx0
      have t2 := O.mul_nonneg _ _ (BDom.subNN K O _ _ cf) Jx
      have t3 := BDom.subNN K O _ _ hj
      have t4 := BDom.subNN K O _ _ hz
      have s : O.le K.zero (K.neg (cN K 100)) := by
        refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
          (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 1800) hx1) (O.mul_nonneg _ _ (BDom.cnn K O h1 1500) t3))
          (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 800) t1) (O.mul_nonneg _ _ (BDom.cnn K O h1 800) t2)))
          (O.mul_nonneg _ _ (BDom.cnn K O h1 800) t4))
        unfold FJ5.Z
        generalize cN K f = c; generalize cN K (j + 1) = J; generalize FJ5.X K Q = x
        unfold SU2Char.cN; ring_z
      have p : YMChain.Pos K O (cN K 100) := BDom.posS K O h1 h10 99
      have le0 : O.le (cN K 100) K.zero :=
        DiagCIg.le_of_sub K O _ _ (BDom.nn_of_eq K O _ _ (by lib_ring) s)
      exact absurd (O.le_antisymm _ _ le0 p.1) p.2

/-! ## sizes: 15 ≤ 2u and 2 ≤ 5uτ -/

theorem u15 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (x0 : O.le K.zero (FJ5.X K Q))
    (j f g : Nat) (hf : f = g + 16) (hz : O.le (cN K 8) (FJ5.Z K Q j f)) :
    O.le (cN K 15) (K.mul (cN K 2) (uu K Q j f)) := by
  have sl := O.mul_nonneg _ _ (BDom.cnn K O h1 ((g + 16) * (g + j))) x0
  have t4 := BDom.subNN K O _ _ hz
  have p17 : YMChain.Pos K O (cN K 17) := BDom.posS K O h1 h10 16
  apply DiagCIg.le_of_sub K O
  apply BDom.nnC K O _ _ p17
  refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (BDom.cnn K O h1 2) sl) (O.mul_nonneg _ _ (BDom.cnn K O h1 32) t4)) h1)
  subst hf
  unfold uu tau FJ5.Z
  repeat (first | rw [SU2CharExp.cN_mul] | rw [cN_add])
  generalize cN K g = a; generalize cN K j = b; generalize FJ5.X K Q = x
  unfold SU2Char.cN; ring_z

theorem ut5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (x0 : O.le K.zero (FJ5.X K Q))
    (j f g : Nat) (hf : f = g + 16) (hs : O.le K.one (FJ5.S K Q j f)) :
    O.le (cN K 2) (K.mul (K.mul (cN K 5) (uu K Q j f)) (tau K Q j f)) := by
  have sl := O.mul_nonneg _ _ (BDom.cnn K O h1 ((g + 16) * (544 * (g + j) + 33 * ((g + j) * (g + j)))))
    (O.mul_nonneg _ _ x0 x0)
  have t4 := BDom.subNN K O _ _ hs
  have p289 : YMChain.Pos K O (cN K 289) := BDom.posS K O h1 h10 288
  apply DiagCIg.le_of_sub K O
  apply BDom.nnC K O _ _ p289
  refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (BDom.cnn K O h1 640) t4) (O.mul_nonneg _ _ (BDom.cnn K O h1 5) sl)) (BDom.cnn K O h1 62))
  subst hf
  unfold uu tau FJ5.S
  repeat (first | rw [SU2CharExp.cN_mul] | rw [cN_add])
  generalize cN K g = a; generalize cN K j = b; generalize FJ5.X K Q = x
  unfold SU2Char.cN; ring_z

theorem tauPos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (x0 : O.le K.zero (FJ5.X K Q)) (j f : Nat)
    (h5 : O.le (cN K 2) (K.mul (K.mul (cN K 5) (uu K Q j f)) (tau K Q j f))) : YMChain.Pos K O (tau K Q j f) := by
  refine ⟨O.mul_nonneg _ _ (BDom.cnn K O h1 _) x0, fun e => ?_⟩
  rw [e] at h5
  have z : K.mul (K.mul (cN K 5) (uu K Q j f)) K.zero = K.zero := by lib_ring
  rw [z] at h5
  have p2 : YMChain.Pos K O (cN K 2) := BDom.posS K O h1 h10 1
  exact p2.2 (O.le_antisymm _ _ h5 p2.1)

theorem three (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u t : R) (ht : O.le K.zero t)
    (h15 : O.le (cN K 15) (K.mul (cN K 2) u)) (h5 : O.le (cN K 2) (K.mul (K.mul (cN K 5) u) t)) :
    O.le (K.add K.one t) (K.mul (K.mul (cN K 3) u) t) := by
  have p4 : YMChain.Pos K O (cN K 4) := BDom.posS K O h1 h10 3
  apply DiagCIg.le_of_sub K O
  apply BDom.nnC K O _ _ p4
  refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (BDom.cnn K O h1 2) (BDom.subNN K O _ _ h5)) (O.mul_nonneg _ _ ht (BDom.subNN K O _ _ h15)))
    (O.mul_nonneg _ _ (BDom.cnn K O h1 11) ht))
  unfold SU2Char.cN; ring_z

/-! ## W(1 + τ) ≤ 1 and its consequences -/

theorem Wtau (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f : Nat) :
    O.le (K.mul (W K Q j f) (K.add K.one (tau K Q j f))) K.one := by
  have y0 := BDom.pwN K O h1 Q hQ0 2
  have y1 := BDom.pwL K O Q hQ0 hQ1 2
  have x0 : O.le K.zero (FJ5.X K Q) := BDom.subNN K O _ _ y1
  have qd : O.le (K.mul (pwR K (pwR K Q 2) (f + (j + 1))) (K.add (K.add K.one (K.mul (cN K (f + j + 1)) (FJ5.X K Q)))
      (K.mul (cN K (Bonf3.b2 (f + j + 1))) (K.mul (FJ5.X K Q) (FJ5.X K Q))))) K.one :=
    GTail.quad_dec K O h1 (pwR K Q 2) y0 y1 (f + j + 1)
  refine O.le_trans _ _ _ ?_ qd
  apply DiagCIg.le_of_sub K O
  have hb : O.le K.zero (K.mul (pwR K (pwR K Q 2) (f + (j + 1)))
      (K.mul (cN K (Bonf3.b2 (f + j))) (K.mul (FJ5.X K Q) (FJ5.X K Q)))) :=
    O.mul_nonneg _ _ (BDom.pwN K O h1 _ y0 _) (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (O.mul_nonneg _ _ x0 x0))
  refine BDom.nn_of_eq K O _ _ ?_ hb
  unfold W tau
  rw [show Bonf3.b2 (f + j + 1) = Bonf3.b2 (f + j) + (f + j) from rfl, cN_add K (f + j) 1,
    cN_add K (Bonf3.b2 (f + j)) (f + j)]
  generalize pwR K (pwR K Q 2) (f + (j + 1)) = P; generalize cN K (Bonf3.b2 (f + j)) = B
  generalize cN K (f + j) = c; generalize FJ5.X K Q = x
  unfold SU2Char.cN; ring_z

theorem W_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f : Nat) :
    O.le K.zero (W K Q j f) :=
  O.mul_nonneg _ _ (BDom.pwN K O h1 _ (BDom.pwN K O h1 Q hQ0 2) _)
    (HeatGoodL.add_nn K O _ _ h1 (BDom.subNN K O _ _ (BDom.pwL K O Q hQ0 hQ1 2)))

theorem W_le1 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f : Nat) :
    O.le (W K Q j f) K.one := by
  have x0 : O.le K.zero (FJ5.X K Q) := BDom.subNN K O _ _ (BDom.pwL K O Q hQ0 hQ1 2)
  have t0 : O.le K.zero (tau K Q j f) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) x0
  refine O.le_trans _ _ _ (BTail3.le_add_nn K O _ (K.mul (W K Q j f) (tau K Q j f)) _ ?_
    (O.mul_nonneg _ _ (W_nn K O h1 Q hQ0 hQ1 j f) t0)) (Wtau K O h1 Q hQ0 hQ1 j f)
  generalize W K Q j f = w; generalize tau K Q j f = t; lib_ring

theorem rho_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f : Nat) :
    O.le (pwR K (W K Q j f) 4) (W K Q j f) := by
  have w0 := W_nn K O h1 Q hQ0 hQ1 j f
  have s : O.le (K.mul (pwR K (W K Q j f) 3) (W K Q j f)) (K.mul K.one (W K Q j f)) :=
    O.mul_le_mul_right _ _ _ (BDom.pwL K O _ w0 (W_le1 K O h1 Q hQ0 hQ1 j f) 3) w0
  exact O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring))

theorem hDt (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f : Nat) :
    O.le (tau K Q j f) (K.mul (BDom.om K (pwR K (W K Q j f) 4)) (K.add K.one (tau K Q j f))) := by
  have x0 : O.le K.zero (FJ5.X K Q) := BDom.subNN K O _ _ (BDom.pwL K O Q hQ0 hQ1 2)
  have t1 : O.le K.zero (K.add K.one (tau K Q j f)) := HeatGoodL.add_nn K O _ _ h1 (O.mul_nonneg _ _ (BDom.cnn K O h1 _) x0)
  have a := BDom.subNN K O _ _ (Wtau K O h1 Q hQ0 hQ1 j f)
  have b := O.mul_nonneg _ _ (BDom.subNN K O _ _ (rho_le K O h1 Q hQ0 hQ1 j f)) t1
  apply DiagCIg.le_of_sub K O
  refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ a b)
  unfold BDom.om
  generalize pwR K (W K Q j f) 4 = r; generalize W K Q j f = w; generalize tau K Q j f = t
  lib_ring

/-! ## W^{4f}·(105u³)⁴ ≤ 768⁴ -/

theorem hW (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f g : Nat) (hf : f = g + 16) :
    O.le (K.mul (pwR K (W K Q j f) (4 * f))
        (K.mul (K.mul (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f))))
          (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f)))))
        (K.mul (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f))))
          (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f)))))))
      (K.mul (K.mul (cN K 768) (cN K 768)) (K.mul (cN K 768) (cN K 768))) := by
  have x0 : O.le K.zero (FJ5.X K Q) := BDom.subNN K O _ _ (BDom.pwL K O Q hQ0 hQ1 2)
  have t0 : O.le K.zero (tau K Q j f) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) x0
  have w0 := W_nn K O h1 Q hQ0 hQ1 j f
  have u0 : O.le K.zero (uu K Q j f) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) t0
  -- 768·C(f,3) = 105 f³ + slack
  have E : K.mul (cN K 768) (cN K (BTail3.b3 f)) =
      K.add (K.mul (cN K 105) (K.mul (cN K f) (K.mul (cN K f) (cN K f))))
        (K.mul (cN K f) (K.add (K.mul (cN K 352) (cN K g)) (K.mul (cN K 23) (K.mul (cN K g) (cN K g))))) := by
    subst hf; exact BTail3.b3R K g
  have slN : O.le K.zero (K.mul (cN K f) (K.add (K.mul (cN K 352) (cN K g)) (K.mul (cN K 23) (K.mul (cN K g) (cN K g))))) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 f) (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 352) (BDom.cnn K O h1 g))
      (O.mul_nonneg _ _ (BDom.cnn K O h1 23) (O.mul_nonneg _ _ (BDom.cnn K O h1 g) (BDom.cnn K O h1 g))))
  -- 105u³ ≤ 768·P3
  have hP : O.le (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f))))
      (K.mul (cN K 768) (BTail3.P3 K f (tau K Q j f))) := by
    apply DiagCIg.le_of_sub K O
    have c1 := BDom.cnn K O h1 f
    have c2 := BDom.cnn K O h1 (Bonf3.b2 f)
    have rest : O.le K.zero (K.add (K.add K.one (K.mul (cN K f) (tau K Q j f)))
        (K.mul (cN K (Bonf3.b2 f)) (K.mul (tau K Q j f) (tau K Q j f)))) :=
      HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ h1 (O.mul_nonneg _ _ c1 t0))
        (O.mul_nonneg _ _ c2 (O.mul_nonneg _ _ t0 t0))
    refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 768) rest)
      (O.mul_nonneg _ _ slN (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ t0 t0))))
    have r : K.mul (cN K 768) (BTail3.P3 K f (tau K Q j f)) =
        K.add (K.mul (cN K 768) (K.add (K.add K.one (K.mul (cN K f) (tau K Q j f)))
          (K.mul (cN K (Bonf3.b2 f)) (K.mul (tau K Q j f) (tau K Q j f)))))
          (K.mul (K.mul (cN K 768) (cN K (BTail3.b3 f))) (K.mul (tau K Q j f) (K.mul (tau K Q j f) (tau K Q j f)))) := by
      unfold BTail3.P3
      generalize cN K f = a; generalize cN K (Bonf3.b2 f) = b; generalize cN K (BTail3.b3 f) = c
      generalize tau K Q j f = t
      unfold SU2Char.cN; ring_z
    rw [r, E]
    unfold uu
    generalize cN K f = a; generalize cN K (Bonf3.b2 f) = b; generalize cN K g = s
    generalize tau K Q j f = t
    unfold SU2Char.cN; ring_z
  -- W^f·P3 ≤ 1
  have bl := BTail3.binLow K O h1 (tau K Q j f) t0 f
  have wf0 := BDom.pwN K O h1 _ w0 f
  have a2 := N0CellC.mul_le_l K O _ _ (pwR K (W K Q j f) f) wf0 bl
  have wt0 : O.le K.zero (K.mul (W K Q j f) (K.add K.one (tau K Q j f))) :=
    O.mul_nonneg _ _ w0 (HeatGoodL.add_nn K O _ _ h1 t0)
  have a3 : O.le (K.mul (pwR K (W K Q j f) f) (pwR K (K.add K.one (tau K Q j f)) f)) K.one := by
    rw [← BDom.pwM K (W K Q j f) (K.add K.one (tau K Q j f)) f]
    exact BDom.pwL K O _ wt0 (Wtau K O h1 Q hQ0 hQ1 j f) f
  have wp : O.le (K.mul (pwR K (W K Q j f) f) (BTail3.P3 K f (tau K Q j f))) K.one := O.le_trans _ _ _ a2 a3
  -- V = W^f·105u³ ≤ 768
  have a1 := N0CellC.mul_le_l K O _ _ (pwR K (W K Q j f) f) wf0 hP
  have a4 := N0CellC.mul_le_l K O _ _ (cN K 768) (BDom.cnn K O h1 768) wp
  have V : O.le (K.mul (pwR K (W K Q j f) f) (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f)))))
      (cN K 768) := by
    refine O.le_trans _ _ _ a1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a4 (N0Close.le_eq K O _ _ ?_)))
    · generalize pwR K (W K Q j f) f = p; generalize BTail3.P3 K f (tau K Q j f) = q; lib_ring
    · lib_ring
  have V0 : O.le K.zero (K.mul (pwR K (W K Q j f) f) (K.mul (cN K 105) (K.mul (uu K Q j f) (K.mul (uu K Q j f) (uu K Q j f))))) :=
    O.mul_nonneg _ _ wf0 (O.mul_nonneg _ _ (BDom.cnn K O h1 105) (O.mul_nonneg _ _ u0 (O.mul_nonneg _ _ u0 u0)))
  have c768 := BDom.cnn K O h1 768
  have V2 := BTail3.mulMono K O _ _ _ _ V0 V c768 V
  have V4 := BTail3.mulMono K O _ _ _ _ (O.mul_nonneg _ _ V0 V0) V2 (O.mul_nonneg _ _ c768 c768) V2
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) V4
  have eω : pwR K (W K Q j f) (4 * f) = K.mul (K.mul (K.mul (K.mul K.one (pwR K (W K Q j f) f)) (pwR K (W K Q j f) f))
      (pwR K (W K Q j f) f)) (pwR K (W K Q j f) f) := by
    rw [show 4 * f = f * 4 by lib_nat, ← BDom.pwP K (W K Q j f) f 4]
    rfl
  rw [eω]
  generalize pwR K (W K Q j f) f = p; generalize uu K Q j f = u
  unfold SU2Char.cN; ring_z

/-! ## one term of the tail -/

theorem poly_le (h1 : O.le K.zero K.one) (Q : R) (x0 : O.le K.zero (FJ5.X K Q)) (j f g : Nat) (hf : f = g + 16) (i : Nat) :
    O.le (K.mul (K.add (cN K (2 * (i + f) + (j + 1))) K.one) (K.mul (cN K (4 * (i + f))) (FJ5.X K Q)))
      (K.mul (K.mul (cN K 13) (uu K Q j f)) (BTail3.q K i)) := by
  apply DiagCIg.le_of_sub K O
  refine BDom.nn_of_eq K O _ (K.mul (cN K (4480 + 9720 * i + 3320 * i * i + 352 * j + 620 * j * i + 208 * j * i * i + 568 * g + 1232 * g * i +
        416 * g * i * i + 22 * g * j + 39 * g * j * i + 13 * g * j * i * i + 18 * g * g + 39 * g * g * i +
        13 * g * g * i * i)) (FJ5.X K Q)) ?_
    (O.mul_nonneg _ _ (BDom.cnn K O h1 _) x0)
  subst hf
  unfold uu tau BTail3.q
  repeat (first | rw [SU2CharExp.cN_mul] | rw [cN_add])
  generalize cN K g = a; generalize cN K j = b; generalize cN K i = c; generalize FJ5.X K Q = x
  unfold SU2Char.cN; ring_z

theorem We_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f i : Nat) :
    O.le (pwR K (K.mul (pwR K (pwR K Q 2) (i + f + (j + 1))) (K.add K.one (FJ5.X K Q))) (4 * (i + f)))
      (K.mul (pwR K (W K Q j f) (4 * f)) (pwR K (pwR K (W K Q j f) 4) i)) := by
  have y0 := BDom.pwN K O h1 Q hQ0 2
  have y1 := BDom.pwL K O Q hQ0 hQ1 2
  have x1 : O.le K.zero (K.add K.one (FJ5.X K Q)) := HeatGoodL.add_nn K O _ _ h1 (BDom.subNN K O _ _ y1)
  have yy : O.le (pwR K (pwR K Q 2) (i + f + (j + 1))) (pwR K (pwR K Q 2) (f + (j + 1))) := by
    rw [show i + f + (j + 1) = f + (j + 1) + i by lib_nat, BDom.pwA K (pwR K Q 2) (f + (j + 1)) i]
    exact O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (BDom.pwN K O h1 _ y0 _) (BDom.pwL K O _ y0 y1 i))
      (N0Close.le_eq K O _ _ (by lib_ring))
  have we : O.le (K.mul (pwR K (pwR K Q 2) (i + f + (j + 1))) (K.add K.one (FJ5.X K Q))) (W K Q j f) :=
    O.mul_le_mul_right _ _ _ yy x1
  have p := BTail3.pwMono K O h1 _ _ (O.mul_nonneg _ _ (BDom.pwN K O h1 _ y0 _) x1) we (4 * (i + f))
  refine O.le_trans _ _ _ p (N0Close.le_eq K O _ _ ?_)
  rw [show 4 * (i + f) = 4 * f + 4 * i by lib_nat, BDom.pwA K (W K Q j f) (4 * f) (4 * i), BDom.pwP K (W K Q j f) 4 i]

theorem term_b (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j f g : Nat)
    (hf : f = g + 16) (i : Nat) :
    O.le (K.neg (K.mul (Cst K Q j f) (K.mul (BTail3.q K i) (pwR K (pwR K (W K Q j f) 4) i)))) (FJ2.T1 K Q j (i + f)) := by
  have y0 := BDom.pwN K O h1 Q hQ0 2
  have y1 := BDom.pwL K O Q hQ0 hQ1 2
  have x0 : O.le K.zero (FJ5.X K Q) := BDom.subNN K O _ _ y1
  have x1 : O.le K.zero (K.add K.one (FJ5.X K Q)) := HeatGoodL.add_nn K O _ _ h1 x0
  have tl : O.le (K.neg (K.mul (K.mul (cN K 54867456000) (FJ2.a K Q j (i + f)))
      (K.mul (K.add (cN K (2 * (i + f) + (j + 1))) K.one)
        (K.mul (K.mul (cN K (4 * (i + f))) (FJ5.X K Q)) (pwR K (K.add K.one (FJ5.X K Q)) (4 * (i + f)))))))
      (FJ2.T1 K Q j (i + f)) := BTail2.term_lo K O h1 Q hQ0 hQ1 j (i + f)
  have aw : K.mul (FJ2.a K Q j (i + f)) (pwR K (K.add K.one (FJ5.X K Q)) (4 * (i + f))) =
      K.mul (FJ2.a K Q j 0) (pwR K (K.mul (pwR K (pwR K Q 2) (i + f + (j + 1))) (K.add K.one (FJ5.X K Q))) (4 * (i + f))) :=
    BTail2.a_w K Q j (i + f)
  refine O.le_trans _ _ _ (BTail3.negLe K O _ _ ?_) tl
  have pl := poly_le K O h1 Q x0 j f g hf i
  have wl := We_le K O h1 Q hQ0 hQ1 j f i
  have we0 : O.le K.zero (pwR K (K.mul (pwR K (pwR K Q 2) (i + f + (j + 1))) (K.add K.one (FJ5.X K Q))) (4 * (i + f))) :=
    BDom.pwN K O h1 _ (O.mul_nonneg _ _ (BDom.pwN K O h1 _ y0 _) x1) _
  have t0 : O.le K.zero (tau K Q j f) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) x0
  have r0 : O.le K.zero (K.mul (K.mul (cN K 13) (uu K Q j f)) (BTail3.q K i)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 13) (O.mul_nonneg _ _ (BDom.cnn K O h1 _) t0)) (BTail3.q_nn K O h1 i)
  have pr := BTail3.mulMono K O _ _ _ _ we0 pl r0 wl
  have a00 : O.le K.zero (K.mul (cN K 54867456000) (FJ2.a K Q j 0)) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 _) (FJ2.a_nn K O h1 Q hQ0 j 0)
  have sc := N0CellC.mul_le_l K O _ _ _ a00 pr
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ sc (N0Close.le_eq K O _ _ ?_))
  · generalize FJ2.a K Q j (i + f) = ae at aw ⊢
    generalize pwR K (K.add K.one (FJ5.X K Q)) (4 * (i + f)) = Pw at aw ⊢
    generalize pwR K (K.mul (pwR K (pwR K Q 2) (i + f + (j + 1))) (K.add K.one (FJ5.X K Q))) (4 * (i + f)) = We at aw ⊢
    generalize FJ2.a K Q j 0 = a0 at aw ⊢
    generalize cN K (2 * (i + f) + (j + 1)) = A; generalize cN K (4 * (i + f)) = B; generalize FJ5.X K Q = x
    generalize cN K 54867456000 = C
    rw [show K.mul (K.mul C ae) (K.mul (K.add A K.one) (K.mul (K.mul B x) Pw)) =
      K.mul (K.mul C (K.mul (K.add A K.one) (K.mul B x))) (K.mul ae Pw) by lib_ring, aw]
    lib_ring
  · unfold Cst
    generalize FJ2.a K Q j 0 = a0; generalize uu K Q j f = u; generalize BTail3.q K i = q
    generalize pwR K (W K Q j f) (4 * f) = w; generalize pwR K (pwR K (W K Q j f) 4) i = p
    generalize cN K 54867456000 = C; generalize cN K 13 = d
    lib_ring

/-! ## the tail hypothesis -/

theorem HT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hxp : YMChain.Pos K O (FJ5.X K Q)) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (FJ5.X K Q)))))
    (j : Nat) (hj : O.le (K.mul (cN K 8) (K.mul (cN K (j + 1)) (FJ5.X K Q))) (cN K 3)) :
    ∀ e1 n, e1 + 1 ≤ n → FJ5.bad K O Q j e1 →
      O.le (K.neg (FJ2.G1 K Q j 0)) (K.add (QBinom.sumN K (FJ2.T1 K Q j) n) (K.neg (QBinom.sumN K (FJ2.T1 K Q j) e1))) := by
  intro f n hn hb
  have x0 := hxp.1
  have ⟨g, hf⟩ := ge16 K O h1 h10 Q x0 hx1 j hj f hb.1
  have ⟨k, hk⟩ := ThetaDup2.le_ex (f + 1) n hn
  have en : n = k + 1 + f := by rw [hk]; lib_nat
  rw [en, BTail3.sumPeel K (FJ2.T1 K Q j) f (k + 1)]
  -- the pieces of BTail3.final
  have h15 := u15 K O h1 h10 Q x0 j f g hf hb.1
  have h5 := ut5 K O h1 h10 Q x0 j f g hf hb.2
  have tP := tauPos K O h1 h10 Q x0 j f h5
  have u0 : O.le K.zero (uu K Q j f) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) tP.1
  have h3 := three K O h1 h10 (uu K Q j f) (tau K Q j f) tP.1 h15 h5
  have w0 := W_nn K O h1 Q hQ0 hQ1 j f
  have ω0 := BDom.pwN K O h1 _ w0 (4 * f)
  have ρ0 := BDom.pwN K O h1 _ w0 4
  have ρ1 : O.le (pwR K (W K Q j f) 4) K.one := O.le_trans _ _ _ (rho_le K O h1 Q hQ0 hQ1 j f) (W_le1 K O h1 Q hQ0 hQ1 j f)
  have D0 : O.le K.zero (BDom.om K (pwR K (W K Q j f) 4)) := BDom.subNN K O _ _ ρ1
  have S0 := BTail3.Sg_nn K O h1 _ ρ0 (k + 1)
  have DS := BTail3.geo_le K O h1 _ ρ0 D0 (k + 1)
  have fin := BTail3.final K O h1 h10 (uu K Q j f) (tau K Q j f) (pwR K (W K Q j f) (4 * f))
    (BTail3.Sg K (pwR K (W K Q j f) 4) (k + 1)) (BDom.om K (pwR K (W K Q j f) 4)) u0 tP ω0 S0 D0 DS
    (hDt K O h1 Q hQ0 hQ1 j f) h3 (hW K O h1 Q hQ0 hQ1 j f g hf) h15
  -- Σ_{i ≤ k} T1(i + f) ≥ −Cst·Sg
  have s := BTail3.sumMono K O _ _ (fun i => term_b K O h1 Q hQ0 hQ1 j f g hf i) (k + 1)
  have hsum : O.le (K.neg (K.mul (Cst K Q j f) (BTail3.Sg K (pwR K (W K Q j f) 4) (k + 1))))
      (QBinom.sumN K (fun i => FJ2.T1 K Q j (i + f)) (k + 1)) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (BTail3.sumNegMul K (Cst K Q j f)
      (fun i => K.mul (BTail3.q K i) (pwR K (pwR K (W K Q j f) 4) i)) (k + 1)).symm) s
  -- Cst·Sg ≤ G1(0)
  have g0 := BTail2.G0_lo K O h1 Q hQ0 hQ1 j
  have a0 : O.le K.zero (K.mul (cN K 203212800) (FJ2.a K Q j 0)) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 _) (FJ2.a_nn K O h1 Q hQ0 j 0)
  have m := N0CellC.mul_le_l K O _ _ _ a0 fin
  have cs : O.le (K.mul (Cst K Q j f) (BTail3.Sg K (pwR K (W K Q j f) 4) (k + 1))) (FJ2.G1 K Q j 0) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) g0))
    · unfold Cst
      generalize FJ2.a K Q j 0 = a; generalize uu K Q j f = u; generalize pwR K (W K Q j f) (4 * f) = w
      generalize BTail3.Sg K (pwR K (W K Q j f) 4) (k + 1) = S
      unfold SU2Char.cN; ring_z
    · generalize FJ2.a K Q j 0 = a
      unfold SU2Char.cN; ring_z
  refine O.le_trans _ _ _ (BTail3.negLe K O _ _ cs) (O.le_trans _ _ _ hsum (N0Close.le_eq K O _ _ ?_))
  generalize QBinom.sumN K (FJ2.T1 K Q j) f = A
  generalize QBinom.sumN K (fun i => FJ2.T1 K Q j (i + f)) (k + 1) = B
  lib_ring

/-- **comparison (B) for every j ≥ 1 on every window with 8jx ≤ 3** (x = 1 − Q², 0 < x ≤ 1/100): FJ5.b_any with
    the tail hypothesis discharged. -/
theorem b_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hxp : YMChain.Pos K O (FJ5.X K Q)) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (FJ5.X K Q)))))
    (j : Nat) (hj : O.le (K.mul (cN K 8) (K.mul (cN K (j + 1)) (FJ5.X K Q))) (cN K 3)) (n : Nat) :
    O.le (K.mul (pwR K Q (4 * (j + 1) + 2)) (DiagWin.Ew K Q (j + 1) n)) (DiagWin.Ew K Q (j + 1 + 1) n) :=
  FJ5.b_any K O h1 h10 Q hQ0 hQ1 hxp hx1 j hj (HT K O h1 h10 Q hQ0 hQ1 hxp hx1 j hj) n

end BTail4

#print axioms BTail4.split16
#print axioms BTail4.ge16
#print axioms BTail4.u15
#print axioms BTail4.ut5
#print axioms BTail4.tauPos
#print axioms BTail4.three
#print axioms BTail4.Wtau
#print axioms BTail4.W_nn
#print axioms BTail4.W_le1
#print axioms BTail4.rho_le
#print axioms BTail4.hDt
#print axioms BTail4.hW
#print axioms BTail4.poly_le
#print axioms BTail4.We_le
#print axioms BTail4.term_b
#print axioms BTail4.HT
#print axioms BTail4.b_all
