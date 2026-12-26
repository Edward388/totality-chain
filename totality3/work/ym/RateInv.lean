/-
  ym/RateInv — T45, CL1-b3, step 4b, route 3, step 3-5b1g: a step of the size of 1/k in the coupling is enough.
    su_app     the sums of ym/RateDiv over two consecutive ranges of boxes
    div_of     if from every J on some sum reaches one fixed δ > 0, the sums reach every bound
    inv_div    **the steps c/(k + 1), c > 0, add up**: the harmonic series on every eighth box, at least c/9 on each range J, 9 J + 8
    RateInv    for every G there are c > 0 and K such that for k ≥ K, β' ≤ G and β' ≤ β ≤ β' + c/(k + 1), a loss at most 1.01 on the box
               k at β' is a loss at most 1.017 at β (open)
    one_inv    **RateInv gives OneCell**
  k + 2 is the logarithm of the side to the base 2, so the step may shrink like 1/log(side); ym/BoxOpen has 1/side^4.
  Status: RateInv is not proved here.  Lean 4 core only, no axioms.
-/
import ym.RateDiv

namespace RateInv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls)
open BandFall (ak ak_suc)
open RateDiv (Su Div Stp RateDiv su_nn)

/-- 1/(k + 1) -/
def rc (k : Nat) : Q := invQ (cN ratR (k + 1))

theorem cp (k : Nat) : Pos ratR ratO (cN ratR (k + 1)) := SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

theorem rc_mul (k : Nat) : ratR.mul (cN ratR (k + 1)) (rc k) = ratR.one := mul_invQ _ (cp k).2

theorem rc_nn (k : Nat) : ratO.le ratR.zero (rc k) := inv_nn _ (cp k)

theorem rc_mono (a b : Nat) (h : a ≤ b) : ratO.le (rc b) (rc a) := by
  obtain ⟨d, rfl⟩ := FallIff.ex_add a b h
  have m := B2Box.cN_le ratR ratO one_nn (a + 1) d
  rw [Nat.add_right_comm a 1 d] at m
  have p := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (rc_nn a) (rc_nn (a + d))) (UVRec.to_sub ratR ratO _ _ m)
  have ea := rc_mul a
  have eb := rc_mul (a + d)
  refine UVRec.of_cert ratR ratO _ _ _ p ?_
  generalize rc a = x at *
  generalize rc (a + d) = y at *
  generalize cN ratR (a + 1) = A at *
  generalize cN ratR (a + d + 1) = B at *
  refine Eq.trans (b := ratR.add (ratR.mul x ratR.one) (ratR.neg (ratR.mul y ratR.one))) (by lib_ring) ?_
  refine Eq.trans (b := ratR.add (ratR.mul x (ratR.mul B y)) (ratR.neg (ratR.mul y (ratR.mul A x)))) (by rw [ea, eb]) ?_
  lib_ring

theorem su_app (st : Nat → Q) (J n : Nat) : ∀ m, Su st J (n + m) = ratR.add (Su st J n) (Su st (J + 8 * n) m)
  | 0 => by
    show Su st J n = ratR.add (Su st J n) ratR.zero
    generalize Su st J n = x
    lib_ring
  | m + 1 => by
    have e : J + 8 * (n + m) + 8 = J + 8 * n + 8 * m + 8 := by lib_nat
    show ratR.add (Su st J (n + m)) (st (J + 8 * (n + m) + 8)) = ratR.add (Su st J n) (ratR.add (Su st (J + 8 * n) m) (st (J + 8 * n + 8 * m + 8)))
    rw [su_app st J n m, e]
    generalize Su st J n = x
    generalize Su st (J + 8 * n) m = y
    generalize st (J + 8 * n + 8 * m + 8) = z
    lib_ring

/-- **one amount again and again** -/
theorem div_of (st : Nat → Q) (δ G : Q) (hδ : Pos ratR ratO δ) (h : ∀ J, ∃ n, ratO.le δ (Su st J n)) : Div st G := fun J => by
  have r : ∀ N J, ∃ n, ratO.le (ak δ N) (Su st J n) := fun N => by
    induction N with
    | zero => exact fun J => ⟨0, R2aAbs.leq ratR ratO _ _ (by
        show ratR.mul ratR.zero δ = ratR.zero
        lib_ring)⟩
    | succ N ih =>
      intro J
      obtain ⟨n, hn⟩ := ih J
      obtain ⟨m, hm⟩ := h (J + 8 * n)
      refine ⟨n + m, ?_⟩
      rw [ak_suc, su_app]
      exact ratO.add_le_add _ _ _ _ hn hm
  obtain ⟨N, hN⟩ := UpperRat.harchQ δ G hδ.1 hδ.2
  obtain ⟨n, hn⟩ := r N J
  refine ⟨n, ratO.le_trans _ _ _ ?_ hn⟩
  cases ratO.le_total (ak δ N) G with
  | inl b => exact absurd b hN
  | inr b => exact b

theorem su_low (st : Nat → Q) (J : Nat) (b : Q) (h : ∀ i, i ≤ J → ratO.le b (st (J + 8 * i + 8))) : ∀ n, n ≤ J + 1 → ratO.le (ak b n) (Su st J n)
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.zero b = ratR.zero
      lib_ring)
  | n + 1, hn => by
    rw [ak_suc]
    exact ratO.add_le_add _ _ _ _ (su_low st J b h n (Nat.le_of_succ_le hn)) (h n (Nat.le_of_succ_le_succ hn))

/-- **the harmonic steps add up** -/
theorem inv_div (c G : Q) (hc : Pos ratR ratO c) : Div (fun k => ratR.mul c (rc k)) G := by
  obtain ⟨δ, hδ, e⟩ := part (cN ratR 9) c (cp 8) hc
  refine div_of _ δ G hδ (fun J => ⟨J + 1, ?_⟩)
  have b : ∀ i, i ≤ J → ratO.le (ratR.mul c (rc (J + 8 * J + 8))) (ratR.mul c (rc (J + 8 * i + 8))) := fun i hi => by
    have m := rc_mono (J + 8 * i + 8) (J + 8 * J + 8) (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hi) J) 8)
    refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hc.1 (UVRec.to_sub ratR ratO _ _ m)) ?_
    generalize rc (J + 8 * i + 8) = x
    generalize rc (J + 8 * J + 8) = y
    lib_ring
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (su_low (fun k => ratR.mul c (rc k)) J _ b (J + 1) (Nat.le_refl _))
  have u := rc_mul (J + 8 * J + 8)
  have i : J + 8 * J + 8 + 1 = 9 * (J + 1) := by lib_nat
  rw [i, SU2CharExp.cN_mul] at u
  show δ = ratR.mul (cN ratR (J + 1)) (ratR.mul c (rc (J + 8 * J + 8)))
  rw [← e]
  generalize rc (J + 8 * J + 8) = r at *
  generalize cN ratR (J + 1) = s at *
  generalize cN ratR 9 = t at *
  refine Eq.trans (b := ratR.mul δ (ratR.mul (ratR.mul t s) r)) ?_ (by lib_ring)
  rw [u]
  lib_ring

/-- **a step of the size of 1/k (open)** -/
def RateInv : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (c : Q) (K : Nat), Pos ratR ratO c ∧ Stp (fun k => ratR.mul c (rc k)) K G

theorem div_inv (R : RateInv) : RateDiv := fun G hG => by
  obtain ⟨c, K, hc, S⟩ := R G hG
  exact ⟨_, K, fun k => ratO.mul_nonneg _ _ hc.1 (rc_nn k), inv_div c G hc, S⟩

/-- **OneCell from a step of the size of 1/k** -/
theorem one_inv (R : RateInv) : OneCell := RateDiv.one_div (div_inv R)

end RateInv

#print axioms RateInv.rc_mono
#print axioms RateInv.su_app
#print axioms RateInv.div_of
#print axioms RateInv.inv_div
#print axioms RateInv.one_inv
