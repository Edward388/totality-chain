/-
  ym/TrunProd — T45, CL1-b3, step 4b, route 3, step 3-4: the exponential truncated in every step against the exponential truncated once.
    e_fac       E_N(y) = N! e_N(y): the two normalisations of the truncated exponential
    prod_close  **|Π_{s<P} e_N(x_s) − e_N(Σ_{s<P} x_s)| ≤ Π e_N(b_s) − e_N(Σ b_s)** for rational |x_s| ≤ b_s
    int_close   the same for the SU(2) product Haar integrals of two polynomials with these values at the unit configurations
    int_small   **for equal bounds b the difference of the integrals is eventually below every δ > 0**, uniformly in the integrands
  Lean 4 core only, no axioms.
-/
import ym.LinkOut
import ym.TruncErr
import ym.ExpGain
import ym.RadMom
import ym.PolyJensen

namespace TrunProd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut
open ExpProdE LinkIntegral RadMom SU2Char ExpRat

/-! ## the normalisation -/

/-- N! -/
def fc : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul (cN ratR (n + 1)) (fc n)

theorem fc_cf : ∀ n, ratR.mul (fc n) (cfQ n) = ratR.one
  | 0 => ratR.one_mul _
  | n + 1 => by
    show ratR.mul (ratR.mul (cN ratR (n + 1)) (fc n)) (cfQ (n + 1)) = ratR.one
    refine Eq.trans (b := ratR.mul (fc n) (ratR.mul (cN ratR (n + 1)) (cfQ (n + 1)))) (by
      generalize cN ratR (n + 1) = a
      generalize fc n = b
      generalize cfQ (n + 1) = c
      lib_ring) ?_
    rw [ExpGain.cf_succ]
    exact fc_cf n

theorem e_fac (y : Q) : ∀ n, PolyJensen.E ratR y n = ratR.mul (fc n) (expR ratR cfQ n y)
  | 0 => by
    show ratR.one = ratR.mul ratR.one (ratR.add ratR.zero (ratR.mul ratR.one ratR.one))
    lib_ring
  | n + 1 => by
    show ratR.add (pwR ratR y (n + 1)) (ratR.mul (cN ratR (n + 1)) (PolyJensen.E ratR y n)) =
      ratR.mul (ratR.mul (cN ratR (n + 1)) (fc n)) (ratR.add (expR ratR cfQ n y) (ratR.mul (cfQ (n + 1)) (pwR ratR y (n + 1))))
    rw [e_fac y n]
    have h : ratR.mul (ratR.mul (cN ratR (n + 1)) (fc n)) (cfQ (n + 1)) = ratR.one := fc_cf (n + 1)
    generalize cN ratR (n + 1) = a at h ⊢
    generalize fc n = b at h ⊢
    generalize cfQ (n + 1) = c at h ⊢
    generalize pwR ratR y (n + 1) = p
    generalize expR ratR cfQ n y = e
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul a b) c) p) (ratR.mul (ratR.mul a b) e)) ?_ (by lib_ring)
    rw [h]
    lib_ring

/-! ## the difference at a point -/

theorem ab_mul2 (x y b c : Q) (h : ab ratR ratO x b) (g : ab ratR ratO y c) : ab ratR ratO (ratR.mul x y) (ratR.mul b c) := by
  have h1 := UVRec.to_sub ratR ratO _ _ h.1
  have h2 := UVRec.to_sub ratR ratO _ _ h.2
  have g1 := UVRec.to_sub ratR ratO _ _ g.1
  have g2 := UVRec.to_sub ratR ratO _ _ g.2
  have tw : YMChain.Pos ratR ratO (ratR.add ratR.one ratR.one) := by
    have t := ActLog.cN_pos 2 (Nat.succ_pos 1)
    rw [show cN ratR 2 = ratR.add ratR.one ratR.one by
      show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = _
      lib_ring] at t
    exact t
  constructor
  · apply UVRec.of_sub ratR ratO
    refine B2Box.nn_cancel ratR ratO _ _ tw (ratO.le_trans _ _ _ (ExpProdTail.nn_add ratR ratO (ratO.mul_nonneg _ _ h1 g2) (ratO.mul_nonneg _ _ h2 g1)) (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
  · apply UVRec.of_sub ratR ratO
    refine B2Box.nn_cancel ratR ratO _ _ tw (ratO.le_trans _ _ _ (ExpProdTail.nn_add ratR ratO (ratO.mul_nonneg _ _ h1 g1) (ratO.mul_nonneg _ _ h2 g2)) (R2aAbs.leq ratR ratO _ _ (by lib_ring)))

theorem ab_self (a : Q) (h : ratO.le ratR.zero a) : ab ratR ratO a a := ⟨ratO.le_refl _, by
  apply UVRec.of_sub ratR ratO
  exact ratO.le_trans _ _ _ (ExpProdTail.nn_add ratR ratO h h) (R2aAbs.leq ratR ratO _ _ (by lib_ring))⟩

/-- a tree with nonnegative constants -/
theorem ev_ab (x b : Nat → Q) (h : ∀ i, ab ratR ratO (x i) (b i)) : ∀ e : PE Q, PosC ratR ratO e → ab ratR ratO (evR ratR x e) (evR ratR b e)
  | .c a, ha => ab_self a ha
  | .v i, _ => h i
  | .add e f, ⟨he, hf⟩ => ab_add ratR ratO _ _ _ _ (ev_ab x b h e he) (ev_ab x b h f hf)
  | .mul e f, ⟨he, hf⟩ => ab_mul2 _ _ _ _ (ev_ab x b h e he) (ev_ab x b h f hf)

/-- the bound of the difference -/
def Er (N P : Nat) (b : Nat → Q) : Q := ratR.add (prodR ratR cfQ N b P) (ratR.neg (expR ratR cfQ N (sumR ratR b P)))

theorem er_eq (N P : Nat) (x : Nat → Q) : evR ratR x (dE ratR cfQ N P) = Er N P x := by
  unfold Er
  rw [← dE_eq ratR cfQ rfl lawQ x N P]
  generalize evR ratR x (dE ratR cfQ N P) = d
  generalize expR ratR cfQ N (sumR ratR x P) = a
  lib_ring

/-- **the difference at a point** -/
theorem prod_close (N P : Nat) (x b : Nat → Q) (h : ∀ i, ab ratR ratO (x i) (b i)) : ab ratR ratO (Er N P x) (Er N P b) := by
  rw [← er_eq, ← er_eq]
  exact ev_ab x b h _ (dE_pos ratR ratO cfQ one_nn cfQ_nn N P)

/-! ## the difference of the integrals -/

theorem int_le_add (n : Nat) (F H : MP) (T : Q) (h : ∀ c : List (Nat → Q), c.length = n → UC c → ratO.le (evC SU2.N F c) (ratR.add (evC SU2.N H c) T)) :
    ratO.le (integN SU2 haarSU2 n F) (ratR.add (integN SU2 haarSU2 n H) T) := by
  have e : integN SU2 haarSU2 n (mpC T) = T := HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok n) T
  have a := int_mono n F (mpAdd H (mpC T)) (fun c hc uc => ratO.le_trans _ _ _ (h c hc uc) (R2aAbs.leq ratR ratO _ _ (by
    rw [HaarGenE.evC_add SU2]
    exact congrArg (ratR.add _) (evP_C _ T).symm)))
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  refine (HaarGenS.integN_app SU2 haarSU2 n H (mpC T)).trans ?_
  rw [e]
  rfl

theorem int_close (n N P : Nat) (F H : MP) (x : List (Nat → Q) → Nat → Q) (b : Nat → Q)
    (hx : ∀ c, c.length = n → UC c → ∀ i, ab ratR ratO (x c i) (b i))
    (hF : ∀ c, c.length = n → UC c → evC SU2.N F c = prodR ratR cfQ N (x c) P)
    (hH : ∀ c, c.length = n → UC c → evC SU2.N H c = expR ratR cfQ N (sumR ratR (x c) P)) :
    ratO.le (integN SU2 haarSU2 n F) (ratR.add (integN SU2 haarSU2 n H) (Er N P b)) ∧ ratO.le (integN SU2 haarSU2 n H) (ratR.add (integN SU2 haarSU2 n F) (Er N P b)) := by
  constructor
  · refine int_le_add n F H _ (fun c hc uc => ?_)
    have a := UVRec.to_sub ratR ratO _ _ (prod_close N P (x c) b (hx c hc uc)).1
    rw [hF c hc uc, hH c hc uc]
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
    generalize Er N P b = t
    unfold Er
    lib_ring
  · refine int_le_add n H F _ (fun c hc uc => ?_)
    have a := UVRec.to_sub ratR ratO _ _ (prod_close N P (x c) b (hx c hc uc)).2
    rw [hF c hc uc, hH c hc uc]
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
    generalize Er N P b = t
    unfold Er
    lib_ring

/-- **the difference is eventually below every δ > 0** -/
theorem int_small (b δ : Q) (hb : ratPos.nn b) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) (P : Nat) : ∃ N0, ∀ j, ∀ (n : Nat) (F H : MP) (x : List (Nat → Q) → Nat → Q),
    (∀ c, c.length = n → UC c → ∀ i, ab ratR ratO (x c i) b) →
    (∀ c, c.length = n → UC c → evC SU2.N F c = prodR ratR cfQ (N0 + j) (x c) (P + 1)) →
    (∀ c, c.length = n → UC c → evC SU2.N H c = expR ratR cfQ (N0 + j) (sumR ratR (x c) (P + 1))) →
    ratO.le (integN SU2 haarSU2 n F) (ratR.add (integN SU2 haarSU2 n H) δ) ∧ ratO.le (integN SU2 haarSU2 n H) (ratR.add (integN SU2 haarSU2 n F) δ) := by
  obtain ⟨N0, h0⟩ := TruncErr.T_small b δ hb hδ hδ0 P
  refine ⟨N0, fun j n F H x hx hF hH => ?_⟩
  have a := int_close n (N0 + j) (P + 1) F H x (fun _ => b) hx hF hH
  have t : ratO.le (Er (N0 + j) (P + 1) (fun _ => b)) δ := h0 j
  exact ⟨ratO.le_trans _ _ _ a.1 (ratO.add_le_add _ _ _ _ (ratO.le_refl _) t), ratO.le_trans _ _ _ a.2 (ratO.add_le_add _ _ _ _ (ratO.le_refl _) t)⟩

end TrunProd

#print axioms TrunProd.e_fac
#print axioms TrunProd.prod_close
#print axioms TrunProd.int_close
#print axioms TrunProd.int_small
