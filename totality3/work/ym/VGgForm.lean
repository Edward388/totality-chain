/-
  ym/VGgForm — T45, G78m 6f-A′-2c: one box moment against the reference window.
  A_N = Σ_{|c| ≤ N} Q^(c²), V_N = Σ c²Q^(c²), t_N, T'_N the alternating sums; Ev/Od the two parity forms of VGgSplit at a window W:
    b_shrink   |k·c'·a| ≤ b from |k·c·a| ≤ b and 0 ≤ c' ≤ c
    form_ev, form_od   **|20·(g − (V_N − m²A_N))| ≤ w²A_N** for g = Ev_W or Od_W, N ≤ W ≤ N + 16,
               given the theta bounds of VThEv at W, 3 ≤ A_N²x and 20000τ_N ≤ w⁴ (VGgCore, VGgTail)
    near_of    the bound in the form VSosP.Near once 20η = w²A_N
  Lean 4 core only, no axioms.
-/
import ym.VGgCore
import ym.VGgTail
import ym.VGgSplit
import ym.VSosP

namespace VGgForm

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VGgCore

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Ev (Q : R) (W m : Nat) : R :=
  K.add (K.add (AltDiff.tU K (VThEv.g2 K Q) W) (K.neg (K.mul (cN K (m * m)) (th3 K Q W))))
    (K.add (AltDiff.tS K (VThEv.g2 K Q) W) (K.neg (K.mul (cN K (m * m)) (th4 K Q W))))

def Od (Q : R) (W m : Nat) : R :=
  K.add (K.add (AltDiff.tU K (VThEv.g2 K Q) W) (K.neg (K.mul (cN K (m * m)) (th3 K Q W))))
    (K.neg (K.add (AltDiff.tS K (VThEv.g2 K Q) W) (K.neg (K.mul (cN K (m * m)) (th4 K Q W)))))

theorem b_shrink (h1 : O.le K.zero K.one) (k c c' a b : R) (hk : O.le K.zero k) (h : B K O b (K.mul k (K.mul c a)))
    (hc' : O.le K.zero c') (hcc : O.le c' c) : B K O b (K.mul k (K.mul c' a)) := by
  have b0 := b_nn K O h1 _ _ h
  have dc := VHPart.le_sub K O _ _ hcc
  cases O.le_total K.zero a with
  | inl ha =>
    constructor
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hk (O.mul_nonneg _ _ hc' ha)) b0) (by lib_ring)
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ h.2) (O.mul_nonneg _ _ hk (O.mul_nonneg _ _ dc ha))) (by lib_ring)
  | inr ha =>
    have na := VHPart.le_sub K O _ _ ha
    constructor
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ h.1) (O.mul_nonneg _ _ hk (O.mul_nonneg _ _ dc na))) (by lib_ring)
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ b0 (O.mul_nonneg _ _ hk (O.mul_nonneg _ _ hc' na))) (by lib_ring)

section
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q w : R) (N d m : Nat)
  (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
  (hx0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q)))) (hxw : O.le (K.add K.one (K.neg (K.mul Q Q))) w)
  (hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) (hw1 : O.le w K.one)
  (hwp : YMChain.Pos K O w) (hA : YMChain.Pos K O (th3 K Q N)) (hA1 : O.le K.one (th3 K Q N))
  (h3 : O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q)))))
  (hd : d ≤ 16)
  (hT : B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q (N + d)) (AltDiff.tS K (VThEv.g2 K Q) (N + d)))))
  (ht : B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q (N + d)) (th4 K Q (N + d)))))
  (hm : O.le (K.mul (cN K (m * m)) (K.mul w w)) (cN K 6))
  (hτ : O.le (K.mul (cN K 20000) (VGgTail.tau K Q N)) (K.mul (K.mul w w) (K.mul w w)))

include h1 h10 hQ hQ1 hx0 hxw hx10 hw1 hwp hA hA1 h3 hd hT ht hm hτ in
theorem form_both : B K O (K.mul (K.mul w w) (th3 K Q N))
      (K.mul (cN K 20) (K.add (Ev K Q (N + d) m) (K.neg (K.add (AltDiff.tU K (VThEv.g2 K Q) N) (K.neg (K.mul (cN K (m * m)) (th3 K Q N)))))))
    ∧ B K O (K.mul (K.mul w w) (th3 K Q N))
      (K.mul (cN K 20) (K.add (Od K Q (N + d) m) (K.neg (K.add (AltDiff.tU K (VThEv.g2 K Q) N) (K.neg (K.mul (cN K (m * m)) (th3 K Q N))))))) := by
  have wA := VGgTail.win_A K O h1 Q hQ hQ1 N d hd
  have wV := VGgTail.win_V K O h1 Q hQ hQ1 N d hd
  have AW : O.le (th3 K Q N) (th3 K Q (N + d)) := VThetaLo.le_of_sub_nn K O _ _ wA.1
  have hT' := b_shrink K O h1 (cN K 4) _ (th3 K Q N) _ _ (B2Box.cN_nn K O h1 4) hT hA.1 AW
  have ht' := b_shrink K O h1 (cN K 729) _ (th3 K Q N) _ _ (B2Box.cN_nn K O h1 729) ht hA.1 AW
  have c := core K O h1 h10 _ w (th3 K Q N) (AltDiff.tS K (VThEv.g2 K Q) (N + d)) (th4 K Q (N + d))
    (K.add (th3 K Q (N + d)) (K.neg (th3 K Q N))) (K.add (AltDiff.tU K (VThEv.g2 K Q) (N + d)) (K.neg (AltDiff.tU K (VThEv.g2 K Q) N)))
    (cN K (m * m)) (VGgTail.tau K Q N) hx0 hxw hx10 hw1 hwp hA hA1 h3 (B2Box.cN_nn K O h1 _) hm hT' ht' wA.1 wA.2 wV.1 wV.2 hτ
  constructor
  · refine b_eq K O _ _ _ _ c.1 rfl ?_
    unfold Ev
    generalize AltDiff.tU K (VThEv.g2 K Q) (N + d) = a
    generalize AltDiff.tU K (VThEv.g2 K Q) N = b
    generalize AltDiff.tS K (VThEv.g2 K Q) (N + d) = c
    generalize th3 K Q (N + d) = e
    generalize th3 K Q N = f
    generalize th4 K Q (N + d) = g
    generalize cN K (m * m) = u
    generalize cN K 20 = v
    lib_ring
  · refine b_eq K O _ _ _ _ c.2 rfl ?_
    unfold Od
    generalize AltDiff.tU K (VThEv.g2 K Q) (N + d) = a
    generalize AltDiff.tU K (VThEv.g2 K Q) N = b
    generalize AltDiff.tS K (VThEv.g2 K Q) (N + d) = c
    generalize th3 K Q (N + d) = e
    generalize th3 K Q N = f
    generalize th4 K Q (N + d) = g
    generalize cN K (m * m) = u
    generalize cN K 20 = v
    lib_ring
end

/-- from |20·(g − (V − m²S))| ≤ 20η to the Near form of VSosP with ρ 0 = n, j: m = n + j -/
theorem near_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (ρ : Nat → R) (gj V S η : R) (n j : Nat) (hρ : ρ 0 = cN K n)
    (h : B K O (K.mul (cN K 20) η) (K.mul (cN K 20) (K.add gj (K.neg (K.add V (K.neg (K.mul (cN K ((n + j) * (n + j))) S)))))))
    (g : Nat → R) (hg : g j = gj) : VSosP.Near K O ρ g V S η j := by
  have b := b_cancel K O (cN K 20) _ _ (B2Box.pos_succ K O h1 h10 19) h
  have e : cN K ((n + j) * (n + j)) = K.mul (VSosP.NJ K ρ j) (VSosP.NJ K ρ j) := by
    unfold VSosP.NJ
    rw [hρ, SU2CharExp.cN_mul K (n + j) (n + j), cN_add K n j]
  rw [e] at b
  unfold VSosP.Near
  rw [hg]
  constructor
  · exact lby K O _ _ _ (VHPart.le_sub K O _ _ b.1) (by lib_ring)
  · exact lby K O _ _ _ (VHPart.le_sub K O _ _ b.2) (by lib_ring)

#print axioms VGgForm.b_shrink
#print axioms VGgForm.form_both
#print axioms VGgForm.near_of

end VGgForm
