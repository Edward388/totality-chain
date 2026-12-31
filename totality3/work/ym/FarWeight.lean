/-
  ym/FarWeight — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 42): the weight of the configurations which are not
  small, bounded by a polynomial of small integral.
  β is the product over the links of be (M+7), q ≥ 0 with (4 + t²) q = 16, so 2 + y ≤ q at a link which is not small.
    La       Σ over the links of the product with q^(M+7) be 0 at that link
    dom      **β(g) ≤ La(g) when g is not small**
    La_pn, La_nn   La is a polynomial and is ≥ 0
    La_I     **∫ La ≤ n η ∫ β when 56 q^(M+7) (M+8)³ ≤ 168 · 4^(M+5) η**; as q < 4 the number η is as small as one likes for large M
    split    the weight with the cost ε for small and κ for other configurations is at most ε β + κ La
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.WeightMass

namespace FarWeight

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv CubeMono PolyInv SliceGp LinkInv PolyMap PushPoly PushProd PolyLoss ChiExp CellPick WeightMass
open SU2Char (cN)

section
variable (M : Nat) (q : Q)

/-- the weight of the n links, starting at the index i -/
def B (n i : Nat) : Cf ratR n → Q := chn (fun _ => be (M + 7)) n i
/-- the bound at a link which is not small -/
def L1 (g : Un ratR) : Q := ratR.mul (HaarChi.pw q (M + 7)) (be 0 g)
def La : (n i : Nat) → Cf ratR n → Q
  | 0, _, _ => ratR.zero
  | n + 1, i, g => ratR.add (ratR.mul (L1 M q g.1) (B M n (i + 1) g.2)) (ratR.mul (be (M + 7) g.1) (La n (i + 1) g.2))

variable (q0 : ratO.le ratR.zero q)

theorem B_nn (n i : Nat) (g : Cf ratR n) : ratO.le ratR.zero (B M n i g) := chn_nn (fun _ => be (M + 7)) (fun _ => be_nn (M + 7)) n i g

theorem pw_nn (q : Q) (q0 : ratO.le ratR.zero q) : ∀ j, ratO.le ratR.zero (HaarChi.pw q j)
  | 0 => IntBox.one_nn'
  | j + 1 => ratO.mul_nonneg _ _ q0 (pw_nn q q0 j)

include q0 in
theorem L1_nn (g : Un ratR) : ratO.le ratR.zero (L1 M q g) := ratO.mul_nonneg _ _ (pw_nn q q0 _) (be_nn 0 g)

include q0 in
theorem La_nn : ∀ (n i : Nat) (g : Cf ratR n), ratO.le ratR.zero (La M q n i g)
  | 0, _, _ => ratO.le_refl _
  | n + 1, i, g => nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (L1_nn M q q0 g.1) (B_nn M n (i + 1) g.2)) (ratO.mul_nonneg _ _ (be_nn _ g.1) (La_nn n (i + 1) g.2))

theorem pd_L1 : Pd (M + 11) (L1 M q) := pd_sc _ _ _ (pd_le 4 (M + 11) (Nat.le_trans (by decide) (Nat.le_add_left 11 M)) _ (pd_be 0))
theorem pd_b7 : Pd (M + 11) (be (M + 7)) := pd_be (M + 7)
theorem B_pn (n i : Nat) : PN (M + 11) n (B M n i) := ConcLoss.chn_pn (fun _ => be (M + 7)) (M + 11) (fun _ => pd_b7 M) n i

/-- **La is a polynomial** -/
theorem La_pn : ∀ n i : Nat, PN (M + 11) n (La M q n i)
  | 0, _ => trivial
  | n + 1, i => ⟨fun y => pd_cg _ _ _ (fun x => by
      show ratR.add (ratR.mul (L1 M q x) (B M n (i + 1) y)) (ratR.mul (be (M + 7) x) (La M q n (i + 1) y)) = ratR.add (ratR.mul (B M n (i + 1) y) (L1 M q x)) (ratR.mul (La M q n (i + 1) y) (be (M + 7) x))
      rw [ratR.mul_comm (L1 M q x), ratR.mul_comm (be (M + 7) x)]) (pd_ad _ _ _ (pd_sc _ (B M n (i + 1) y) _ (pd_L1 M q)) (pd_sc _ (La M q n (i + 1) y) _ (pd_b7 M))),
    fun x => pn_ad _ n _ _ (pn_sc _ n (L1 M q x) _ (B_pn M n (i + 1))) (pn_sc _ n (be (M + 7) x) _ (La_pn n (i + 1)))⟩

variable (t : Q) (hq : ratR.mul (ratR.add (cN ratR 4) (ratR.mul t t)) q = cN ratR 16)

include hq in
/-- the trace at a link which is not small -/
theorem tr_q (g : Un ratR) (h : SlicePath.s1b t g.1 = false) : ratO.le (ratR.add HaarChi.two (tr g)) q := by
  have a := far_s t g h
  rw [← hq] at a
  have p : YMChain.Pos ratR ratO (ratR.add (cN ratR 4) (ratR.mul t t)) := by
    refine HomPos.pos_ge _ ?_
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (cn_nn 3) (SphPos.sq0 t)) ?_
    show ratR.add (ratR.add (ratR.add ratR.one (cN ratR 3)) (ratR.mul t t)) (ratR.neg ratR.one) = _
    generalize cN ratR 3 = z
    lib_ring
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ p
  refine ratO.le_trans _ _ _ (to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ratR.add (cN ratR 4) (ratR.mul t t) = z
  generalize ratR.add HaarChi.two (tr g) = u
  lib_ring

include q0 hq in
/-- **the weight away from the small configurations** -/
theorem dom : ∀ (n i : Nat) (g : Cf ratR n), SlicePath.smb t n g = false → ratO.le (B M n i g) (La M q n i g)
  | 0, _, _, h => nomatch h
  | n + 1, i, g, h => by
    show ratO.le (ratR.mul (be (M + 7) g.1) (B M n (i + 1) g.2)) (ratR.add (ratR.mul (L1 M q g.1) (B M n (i + 1) g.2)) (ratR.mul (be (M + 7) g.1) (La M q n (i + 1) g.2)))
    have b0 := B_nn M n (i + 1) g.2
    have e0 := be_nn (M + 7) g.1
    cases e : SlicePath.s1b t g.1.1 with
    | false =>
      have f := far q q0 g.1 (tr_q q t hq g.1 e) 0 (M + 7)
      rw [Nat.zero_add] at f
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ f)) (ratO.mul_nonneg _ _ e0 (La_nn M q q0 n (i + 1) g.2))) ?_
      show _ = ratR.add (ratR.mul _ (ratR.add (L1 M q g.1) _)) _
      generalize L1 M q g.1 = a
      generalize B M n (i + 1) g.2 = b
      generalize be (M + 7) g.1 = c
      generalize La M q n (i + 1) g.2 = d
      lib_ring
    | true =>
      have h' : SlicePath.smb t n g.2 = false := by
        unfold SlicePath.smb at h
        rw [e] at h
        exact h
      have r := dom n (i + 1) g.2 h'
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ r)) (ratO.mul_nonneg _ _ (L1_nn M q q0 g.1) b0)) ?_
      generalize L1 M q g.1 = a
      generalize B M n (i + 1) g.2 = b
      generalize be (M + 7) g.1 = c
      generalize La M q n (i + 1) g.2 = d
      lib_ring

include q0 hq in
/-- **the weight with the cost** -/
theorem split (n i : Nat) (ε κ : Q) (ε0 : ratO.le ratR.zero ε) (κ0 : ratO.le ratR.zero κ) (g : Cf ratR n) :
    ratO.le (ratR.mul (B M n i g) (cond (SlicePath.smb t n g) ε κ)) (ratR.add (ratR.mul ε (B M n i g)) (ratR.mul κ (La M q n i g))) := by
  have l0 := La_nn M q q0 n i g
  have b0 := B_nn M n i g
  cases e : SlicePath.smb t n g with
  | true =>
    exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ κ0 l0) (by
      show ratR.add _ (ratR.neg (ratR.mul (B M n i g) ε)) = _
      lib_ring)
  | false =>
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ ε0 b0) (ratO.mul_nonneg _ _ κ0 (to_sub ratR ratO _ _ (dom M q q0 t hq n i g e)))) (by
      show ratR.add _ (ratR.neg (ratR.mul (B M n i g) κ)) = _
      lib_ring)

/-! ## the integrals -/

variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w0 : ∀ u, ratO.le ratR.zero (w u)) (hx : Exa w l D) (hD : M + 11 ≤ D)
  (η : Q) (hη : ratO.le (ratR.mul (ratR.mul (cN ratR 56) (HaarChi.pw q (M + 7))) (cN ratR ((M + 8) * ((M + 8) * (M + 8))))) (ratR.mul (cN ratR (168 * 4 ^ (M + 5))) η)) (η0 : ratO.le ratR.zero η)

include hx hD hη η0 in
/-- one link -/
theorem L1_I : ratO.le (I ratR w l (L1 M q)) (ratR.mul η (I ratR w l (be (M + 7)))) := by
  have e : I ratR w l (L1 M q) = ratR.mul (HaarChi.pw q (M + 7)) (cN ratR 56) := by
    refine (I_c ratR w l (HaarChi.pw q (M + 7)) (be 0)).trans ?_
    rw [mass w l D hx 0 (Nat.le_trans (Nat.le_trans (by decide) (Nat.le_add_left 11 M)) hD)]
    rfl
  rw [e, mass w l D hx (M + 7) hD]
  have a := ratO.mul_nonneg _ _ η0 (to_sub ratR ratO _ _ (low M))
  have p : YMChain.Pos ratR ratO (cN ratR ((M + 8) * ((M + 8) * (M + 8)))) := SU2CharExp.pos_of_ge_one ratR ratO one_nn LibRat.one_ne_zero _
    (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ p
  refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ a (to_sub ratR ratO _ _ hη)) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize cN ratR ((M + 8) * ((M + 8) * (M + 8))) = x
  generalize cN ratR (168 * 4 ^ (M + 5)) = y
  generalize cN ratR (raw (M + 7) 2) = z
  generalize HaarChi.pw q (M + 7) = u
  generalize cN ratR 56 = v
  lib_ring

theorem I_mul (n : Nat) (f : Un ratR → Q) (h : Cf ratR n → Q) : I ratR (wn w (n + 1)) (ln l (n + 1)) (fun g => ratR.mul (f g.1) (h g.2)) = ratR.mul (I ratR w l f) (I ratR (wn w n) (ln l n) h) := by
  refine (I_pr ratR w l (wn w n) (ln l n) _).trans ?_
  refine (I_cg ratR w l _ (fun x => ratR.mul (I ratR (wn w n) (ln l n) h) (f x)) (fun x => ?_)).trans ((I_c ratR w l _ f).trans (ratR.mul_comm _ _))
  exact (I_c ratR (wn w n) (ln l n) (f x) h).trans (ratR.mul_comm _ _)

include w0 hx hD hη η0 in
/-- **the integral of La** -/
theorem La_I : ∀ n i : Nat, ratO.le (I ratR (wn w n) (ln l n) (La M q n i)) (ratR.mul (ratR.mul (cN ratR n) η) (I ratR (wn w n) (ln l n) (B M n i)))
  | 0, i => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.mul ratR.one ratR.zero) ratR.zero = ratR.mul (ratR.mul ratR.zero η) _
    lib_ring)
  | n + 1, i => by
    have e1 : I ratR (wn w (n + 1)) (ln l (n + 1)) (La M q (n + 1) i) = ratR.add (ratR.mul (I ratR w l (L1 M q)) (I ratR (wn w n) (ln l n) (B M n (i + 1)))) (ratR.mul (I ratR w l (be (M + 7))) (I ratR (wn w n) (ln l n) (La M q n (i + 1)))) := by
      rw [← I_mul w l n, ← I_mul w l n, ← I_ad]
      rfl
    have e2 : I ratR (wn w (n + 1)) (ln l (n + 1)) (B M (n + 1) i) = ratR.mul (I ratR w l (be (M + 7))) (I ratR (wn w n) (ln l n) (B M n (i + 1))) := by
      rw [← I_mul w l n]
      rfl
    have r := La_I n (i + 1)
    have o := L1_I M q w l D hx hD η hη η0
    have b0 : ratO.le ratR.zero (I ratR w l (be (M + 7))) := I_nn ratR ratO w l w0 _ (be_nn (M + 7))
    have c0 : ratO.le ratR.zero (I ratR (wn w n) (ln l n) (B M n (i + 1))) := I_nn ratR ratO _ _ (wn_nn w w0 n) _ (B_nn M n (i + 1))
    rw [e1, e2]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ o)) (ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ r))) ?_
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR n)) η) _) _ = _
    generalize I ratR w l (L1 M q) = x1
    generalize I ratR w l (be (M + 7)) = x2
    generalize I ratR (wn w n) (ln l n) (B M n (i + 1)) = x3
    generalize I ratR (wn w n) (ln l n) (La M q n (i + 1)) = x4
    generalize cN ratR n = x5
    lib_ring

end

end FarWeight

#print axioms FarWeight.dom
#print axioms FarWeight.La_pn
#print axioms FarWeight.La_nn
#print axioms FarWeight.split
#print axioms FarWeight.L1_I
#print axioms FarWeight.La_I
