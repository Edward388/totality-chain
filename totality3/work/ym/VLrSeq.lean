/-
  ym/VLrSeq — T45, G78m 6f-A′-2c: the box recursions of VLrRec as an instance of the one-sign-change logic VOneCutB.
  Along n = n₀ + 2i: t(i) = TT(n), s(i) = II(n), f(i) = J1(n)/W(n), W(m) = (m+1)(m+4), with
    a = n + 2, b = (n + 4)Q⁴, k = KK(n), k' = KK(n + 2), q = 2Q^((n+3)²)(n + 4)W(n):
    pos_pwR    Q^k > 0 for Q > 0
    kk_pos     KK(n) = 2 + (n+1)(n+4)(1 − Q⁴) > 0 for 0 ≤ Q ≤ 1
    w0v, w2v, w4v   the weights of VLrConc.DD are W(n+2)W(n+4), W(n)W(n+4), W(n)W(n+2)
    tt_nn      **TT(n₀ + 2i) ≥ 0 for every i ≤ M**, from the recursions below M, 0 ≤ DD (concavity), TT, II ≥ 0 at n₀
               and TT ≥ 0, II ≤ 0 at n₀ + 2M
  Lean 4 core only, no axioms.
-/
import ym.VOneCutB
import ym.VLrConc
import ym.OField
import ym.Tail

namespace VLrSeq

open YMChain LinkIntegral SU2Char VLrRec VLrConc

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Wn (m : Nat) : R := K.mul (cN K (m + 1)) (cN K (m + 4))

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
theorem pos_pwR (Q : R) (hQ : YMChain.Pos K O Q) : ∀ k, YMChain.Pos K O (pwR K Q k)
  | 0 => ⟨h1, h10⟩
  | k + 1 => B2Box.pos_mul K O _ _ (pos_pwR Q hQ k) hQ

include h1 h10 in
theorem w_pos (m : Nat) : YMChain.Pos K O (Wn K m) :=
  B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 m) (B2Box.pos_succ K O h1 h10 (m + 3))

include h1 h10 in
theorem kk_pos (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n : Nat) : YMChain.Pos K O (KK K Q n) := by
  have e : KK K Q n = K.add (K.mul (K.mul (cN K (n + 1)) (cN K (n + 4))) (K.add K.one (K.neg (pwR K Q 4)))) (cN K 2) := by
    unfold KK
    have c2 : cN K (n + 2) = K.add K.one (cN K (n + 1)) := rfl
    have c3 : cN K (n + 3) = K.add K.one (K.add K.one (cN K (n + 1))) := rfl
    have c4 : cN K (n + 4) = K.add K.one (K.add K.one (K.add K.one (cN K (n + 1)))) := rfl
    rw [c2, c3, c4]
    generalize cN K (n + 1) = a
    generalize pwR K Q 4 = z
    unfold cN
    ring_z
  have q4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 1)) (B2Box.cN_nn K O h1 (n + 4))) (VHPart.le_sub K O _ _ q4)
  have p2 := B2Box.pos_succ K O h1 h10 1
  rw [e]
  exact ⟨HeatGoodL.add_nn K O _ _ a p2.1, DiagRho.add_ne K O _ _ a p2.1 p2.2⟩

theorem w0v (w : R) (n : Nat) : ep K (rh K w n) VLrConcC.w0 = K.mul (Wn K (n + 2)) (Wn K (n + 4)) := by
  show K.mul (K.mul (NN K (rh K w n) 3) (NN K (rh K w n) 6)) (K.mul (NN K (rh K w n) 5) (NN K (rh K w n) 8))
    = K.mul (K.mul (cN K (n + 3)) (cN K (n + 6))) (K.mul (cN K (n + 5)) (cN K (n + 8)))
  rw [cNN K n 3 (rh K w n) rfl, cNN K n 6 (rh K w n) rfl, cNN K n 5 (rh K w n) rfl, cNN K n 8 (rh K w n) rfl]

theorem w2v (w : R) (n : Nat) : ep K (rh K w n) VLrConcC.w2 = K.mul (Wn K n) (Wn K (n + 4)) := by
  show K.mul (K.mul (NN K (rh K w n) 1) (NN K (rh K w n) 4)) (K.mul (NN K (rh K w n) 5) (NN K (rh K w n) 8))
    = K.mul (K.mul (cN K (n + 1)) (cN K (n + 4))) (K.mul (cN K (n + 5)) (cN K (n + 8)))
  rw [cNN K n 1 (rh K w n) rfl, cNN K n 4 (rh K w n) rfl, cNN K n 5 (rh K w n) rfl, cNN K n 8 (rh K w n) rfl]

theorem w4v (w : R) (n : Nat) : ep K (rh K w n) VLrConcC.w4 = K.mul (Wn K n) (Wn K (n + 2)) := by
  show K.mul (K.mul (NN K (rh K w n) 1) (NN K (rh K w n) 4)) (K.mul (NN K (rh K w n) 3) (NN K (rh K w n) 6))
    = K.mul (K.mul (cN K (n + 1)) (cN K (n + 4))) (K.mul (cN K (n + 3)) (cN K (n + 6)))
  rw [cNN K n 1 (rh K w n) rfl, cNN K n 4 (rh K w n) rfl, cNN K n 3 (rh K w n) rfl, cNN K n 6 (rh K w n) rfl]

include h1 h10 in
/-- concavity of J1/W from 0 ≤ DD -/
theorem cc_of (F : OField.OF K O) (Q w : R) (G : Nat → R) (n : Nat) (hD : O.le K.zero (DD K Q G w n)) :
    O.le (K.add (K.mul (J1 K Q G n) (F.inv (Wn K n))) (K.mul (J1 K Q G (n + 4)) (F.inv (Wn K (n + 4)))))
      (K.add (K.mul (J1 K Q G (n + 2)) (F.inv (Wn K (n + 2)))) (K.mul (J1 K Q G (n + 2)) (F.inv (Wn K (n + 2))))) := by
  have p0 := w_pos K O h1 h10 n
  have p2 := w_pos K O h1 h10 (n + 2)
  have p4 := w_pos K O h1 h10 (n + 4)
  have i0 := F.mul_inv _ p0.2
  have i2 := F.mul_inv _ p2.2
  have i4 := F.mul_inv _ p4.2
  have eD : DD K Q G w n = K.add (K.add (K.neg (K.mul (K.mul (Wn K (n + 2)) (Wn K (n + 4))) (J1 K Q G n)))
      (K.mul (LibRing.castN K 2) (K.mul (K.mul (Wn K n) (Wn K (n + 4))) (J1 K Q G (n + 2)))))
      (K.neg (K.mul (K.mul (Wn K n) (Wn K (n + 2))) (J1 K Q G (n + 4)))) := by
    unfold DD
    rw [w0v, w2v, w4v]
  rw [eD, VSosP.castN_eq] at hD
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ p0 p2) p4)
  refine O.le_trans _ _ _ hD (R2aAbs.leq K O _ _ ?_)
  generalize J1 K Q G n = j0 at i0 ⊢
  generalize J1 K Q G (n + 2) = j2
  generalize J1 K Q G (n + 4) = j4
  generalize F.inv (Wn K n) = v0 at i0 ⊢
  generalize F.inv (Wn K (n + 2)) = v2 at i2 ⊢
  generalize F.inv (Wn K (n + 4)) = v4 at i4 ⊢
  generalize Wn K n = W0 at i0 ⊢
  generalize Wn K (n + 2) = W2 at i2 ⊢
  generalize Wn K (n + 4) = W4 at i4 ⊢
  have e : K.mul (K.mul (K.mul W0 W2) W4) (K.add (K.add (K.mul j2 v2) (K.mul j2 v2)) (K.neg (K.add (K.mul j0 v0) (K.mul j4 v4))))
      = K.add (K.add (K.neg (K.mul (K.mul (K.mul W2 W4) j0) (K.mul W0 v0)))
        (K.mul (cN K 2) (K.mul (K.mul (K.mul W0 W4) j2) (K.mul W2 v2)))) (K.neg (K.mul (K.mul (K.mul W0 W2) j4) (K.mul W4 v4))) := by
    unfold cN
    ring_z
  rw [e, i0, i2, i4]
  unfold cN
  ring_z

include h1 h10 in
/-- **TT ≥ 0 along n₀ + 2i** -/
theorem tt_nn (F : OField.OF K O) (Q w : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (G c : Nat → R) (n0 M : Nat)
    (hr : ∀ i, i < M → Rec K Q G c (n0 + 2 * i) ∧ Rec K Q G c (n0 + 2 * i + 1))
    (hD : ∀ i, i + 1 < M → O.le K.zero (DD K Q G w (n0 + 2 * i)))
    (ht0 : O.le K.zero (TT K Q c n0)) (hs0 : O.le K.zero (II K Q G c n0))
    (htM : O.le K.zero (TT K Q c (n0 + 2 * M))) (hsM : O.le (II K Q G c (n0 + 2 * M)) K.zero) :
    ∀ i, i ≤ M → O.le K.zero (TT K Q c (n0 + 2 * i)) := by
  have hs : ∀ i, n0 + 2 * (i + 1) = n0 + 2 * i + 2 := fun i => by lib_nat
  have hs2 : ∀ i, n0 + 2 * (i + 2) = n0 + 2 * i + 4 := fun i => by lib_nat
  have H : VOneCutB.Seq K O (fun i => TT K Q c (n0 + 2 * i)) (fun i => II K Q G c (n0 + 2 * i))
      (fun i => K.mul (J1 K Q G (n0 + 2 * i)) (F.inv (Wn K (n0 + 2 * i))))
      (fun i => cN K (n0 + 2 * i + 2)) (fun i => K.mul (cN K (n0 + 2 * i + 4)) (pwR K Q 4))
      (fun i => KK K Q (n0 + 2 * i)) (fun i => KK K Q (n0 + 2 * i + 2))
      (fun i => K.mul (K.mul (cN K 2) (pwR K Q ((n0 + 2 * i + 3) * (n0 + 2 * i + 3)))) (K.mul (cN K (n0 + 2 * i + 4)) (Wn K (n0 + 2 * i)))) M := by
    refine ⟨fun i => B2Box.pos_succ K O h1 h10 (n0 + 2 * i + 1),
      fun i => B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (n0 + 2 * i + 3)) (pos_pwR K O h1 h10 Q hQ 4),
      fun i => kk_pos K O h1 h10 Q hQ.1 hQ1 _, fun i => kk_pos K O h1 h10 Q hQ.1 hQ1 _,
      fun i => B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 1) (pos_pwR K O h1 h10 Q hQ _))
        (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (n0 + 2 * i + 3)) (w_pos K O h1 h10 _)),
      ?_, ?_, ?_, hsM, ht0, hs0, htM⟩
    · intro i hi
      have t := t_step K Q G c (n0 + 2 * i) (hr i hi).1 (hr i hi).2
      show K.mul (cN K (n0 + 2 * i + 2)) (TT K Q c (n0 + 2 * (i + 1))) = _
      rw [hs i]
      exact t
    · intro i hi
      have t := i_step K Q G c (n0 + 2 * i) (hr i hi).2
      show K.mul (KK K Q (n0 + 2 * i)) (II K Q G c (n0 + 2 * (i + 1))) = _
      rw [hs i, t, jj_eq]
      have iw := F.mul_inv _ (w_pos K O h1 h10 (n0 + 2 * i)).2
      generalize KK K Q (n0 + 2 * i + 2) = k
      generalize II K Q G c (n0 + 2 * i) = u
      generalize J1 K Q G (n0 + 2 * i) = j
      generalize pwR K Q ((n0 + 2 * i + 3) * (n0 + 2 * i + 3)) = z
      generalize cN K (n0 + 2 * i + 4) = a
      generalize F.inv (Wn K (n0 + 2 * i)) = v at iw ⊢
      generalize Wn K (n0 + 2 * i) = W at iw ⊢
      have e : K.mul (K.mul (K.mul (cN K 2) z) (K.mul a W)) (K.mul j v) = K.mul (K.mul (K.mul (cN K 2) z) (K.mul a j)) (K.mul W v) := by
        lib_ring
      rw [e, iw]
      lib_ring
    · intro i hi
      have c := cc_of K O h1 h10 F Q w G (n0 + 2 * i) (hD i hi)
      show O.le (K.add (K.mul (J1 K Q G (n0 + 2 * i)) (F.inv (Wn K (n0 + 2 * i)))) (K.mul (J1 K Q G (n0 + 2 * (i + 2))) (F.inv (Wn K (n0 + 2 * (i + 2))))))
        (K.add (K.mul (J1 K Q G (n0 + 2 * (i + 1))) (F.inv (Wn K (n0 + 2 * (i + 1))))) (K.mul (J1 K Q G (n0 + 2 * (i + 1))) (F.inv (Wn K (n0 + 2 * (i + 1))))))
      rw [hs i, hs2 i]
      exact c
  intro i hi
  exact VOneCutB.all_nn K O H i hi

end VLrSeq

#print axioms VLrSeq.pos_pwR
#print axioms VLrSeq.kk_pos
#print axioms VLrSeq.w0v
#print axioms VLrSeq.cc_of
#print axioms VLrSeq.tt_nn
