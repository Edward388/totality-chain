/-
  ym/ClassStep — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the classical part of the step law on the symmetric boxes, as a statement.
  Step c: every field u of unit quaternions on the box of side 2^k has a field v on the box of side 2^(k+1) with
  action(v) ≤ action(u) + c/4^k.  In words, the least action of the doubly twisted box grows by at most c/L² when L is doubled.
    spread      on every box of side 2^(k+1) there is a field with action at most 16 (the spread flux)
    step_small  for Step c it is enough to treat the fields u with action at most 16
    step_all    **Step c gives, for all j, a field v on the box k + j with action(v) ≤ action(u) + 2c/4^k**
    low_rate    Step c and a lower bound m that holds in the limit of large boxes give **action(u) ≥ m − 2c/4^k − e on every box, for every e > 0**
    of_rate     conversely, a lower bound m − a/4^k and fields with action at most m + b/4^k give Step (a + b)
  Status: Step is not proved here for any c.  Lean 4 core only, no axioms.
-/
import ym.SymDouble

namespace ClassStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing TwistBox
open TwistGap (H4 qn)
open RpPlaq (sl sl_ext)
open SU2Char (cN)
open YMChain (Pos)
open GBox (stG)
open GainBox (qb)
open SymLow (TA sl_ss)
open TwoBg (vk vk_mul vk_nn)

/-- a field of unit quaternions -/
def Un (u : St → Nat → H4 Q) : Prop := ∀ z μ, qn ratR (u z μ) = ratR.one

/-- **the classical step (open)** -/
def Step (c : Q) : Prop := ∀ (k : Nat) (u : St → Nat → H4 Q), Un u → ∃ v, Un v ∧ ratO.le (TA (qb (k + 1)) v) (ratR.add (TA (qb k) u) (ratR.mul c (vk k)))

/-- the spread flux -/
theorem spread (k : Nat) : ∃ v, Un v ∧ ratO.le (TA (qb (k + 1)) v) (cN ratR 16) := by
  obtain ⟨f1, f2, h1, h2, h⟩ := SymBg.sym_act k
  refine ⟨SymBg.bg f1 f2 (qb (k + 1)), fun z μ => SymBg.bg_un f1 f2 h1 h2 _ z μ, ?_⟩
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h
  unfold TA SymBg.ba
  refine Eq.trans (sl_ext _ _ _ (fun z _ => ?_)) (sl_ss _ _)
  exact (sl_ext _ _ _ (fun p _ => rfl)).trans (sl_ss (fun p => SymBg.bd f1 f2 (qb (k + 1)) z p) pls)

theorem le_addr (a b : Q) (h : ratO.le ratR.zero b) : ratO.le a (ratR.add a b) :=
  UVRec.of_cert ratR ratO _ _ _ h (by lib_ring)

/-- **only the fields with action at most 16 matter** -/
theorem step_small (c : Q) (hc : ratO.le ratR.zero c)
    (h : ∀ (k : Nat) (u : St → Nat → H4 Q), Un u → ratO.le (TA (qb k) u) (cN ratR 16) → ∃ v, Un v ∧ ratO.le (TA (qb (k + 1)) v) (ratR.add (TA (qb k) u) (ratR.mul c (vk k)))) : Step c := fun k u hu => by
  cases ratO.le_total (TA (qb k) u) (cN ratR 16) with
  | inl a => exact h k u hu a
  | inr a =>
    obtain ⟨v, hv, b⟩ := spread k
    exact ⟨v, hv, ratO.le_trans _ _ _ b (ratO.le_trans _ _ _ a (le_addr _ _ (ratO.mul_nonneg _ _ hc (vk_nn k))))⟩

/-- 1/4^k is four times 1/4^(k+1) -/
theorem vk_four (k : Nat) : vk k = ratR.mul (cN ratR 4) (vk (k + 1)) := by
  have a := vk_mul k
  have b := vk_mul (k + 1)
  have c2 : cN ratR (2 ^ (k + 1)) = ratR.mul (cN ratR (2 ^ k)) (cN ratR 2) := SU2CharExp.cN_mul ratR (2 ^ k) 2
  rw [c2] at b
  rw [show cN ratR 4 = ratR.mul (cN ratR 2) (cN ratR 2) from SU2CharExp.cN_mul ratR 2 2]
  generalize cN ratR (2 ^ k) = n at a b
  generalize cN ratR 2 = t at b ⊢
  generalize vk (k + 1) = w at b ⊢
  generalize vk k = v at a ⊢
  refine Eq.trans (b := ratR.mul v (ratR.mul (ratR.mul (ratR.mul n t) (ratR.mul n t)) w)) (by rw [b]; lib_ring) ?_
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul n n) v) (ratR.mul (ratR.mul t t) w)) (by lib_ring) ?_
  rw [a]
  lib_ring

/-- **the steps add up** -/
theorem step_sum (c : Q) (hc : ratO.le ratR.zero c) (S : Step c) (k : Nat) (u : St → Nat → H4 Q) (hu : Un u) :
    ∀ j, ∃ v, Un v ∧ ratO.le (ratR.add (TA (qb (k + j)) v) (ratR.mul (ratR.add c c) (vk (k + j)))) (ratR.add (TA (qb k) u) (ratR.mul (ratR.add c c) (vk k)))
  | 0 => ⟨u, hu, ratO.le_refl _⟩
  | j + 1 => by
    obtain ⟨v, hv, a⟩ := step_sum c hc S k u hu j
    obtain ⟨w, hw, b⟩ := S (k + j) v hv
    refine ⟨w, hw, ratO.le_trans _ _ _ ?_ a⟩
    show ratO.le (ratR.add (TA (qb (k + j + 1)) w) (ratR.mul (ratR.add c c) (vk (k + j + 1)))) _
    have e := vk_four (k + j)
    have p := ratO.mul_nonneg _ _ hc (vk_nn (k + j + 1))
    have b' := UVRec.to_sub ratR ratO _ _ b
    rw [e] at b' ⊢
    rw [show cN ratR 4 = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) from rfl] at b' ⊢
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b' (UVRec.nn_add ratR ratO _ _ p p)) ?_
    lib_ring

theorem step_all (c : Q) (hc : ratO.le ratR.zero c) (S : Step c) (k : Nat) (u : St → Nat → H4 Q) (hu : Un u) (j : Nat) :
    ∃ v, Un v ∧ ratO.le (TA (qb (k + j)) v) (ratR.add (TA (qb k) u) (ratR.mul (ratR.add c c) (vk k))) := by
  obtain ⟨v, hv, a⟩ := step_sum c hc S k u hu j
  exact ⟨v, hv, ratO.le_trans _ _ _ (le_addr _ _ (ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ hc hc) (vk_nn (k + j)))) a⟩

/-- m is a lower bound of the action in the limit of large boxes -/
def LimLow (m : Q) : Prop := ∀ e : Q, Pos ratR ratO e → ∃ J, ∀ j, J ≤ j → ∀ v, Un v → ratO.le m (ratR.add (TA (qb j) v) e)

/-- **the step gives the rate of the lower bound** -/
theorem low_rate (c m : Q) (hc : ratO.le ratR.zero c) (S : Step c) (L : LimLow m) (k : Nat) (u : St → Nat → H4 Q) (hu : Un u) (e : Q) (he : Pos ratR ratO e) :
    ratO.le m (ratR.add (ratR.add (TA (qb k) u) (ratR.mul (ratR.add c c) (vk k))) e) := by
  obtain ⟨J, hJ⟩ := L e he
  obtain ⟨v, hv, a⟩ := step_all c hc S k u hu J
  exact ratO.le_trans _ _ _ (hJ (k + J) (Nat.le_add_left J k) v hv) (ratO.add_le_add _ _ _ _ a (ratO.le_refl e))

/-- **the rates on both sides give the step** -/
theorem of_rate (m a b : Q) (hb : ratO.le ratR.zero b) (L : ∀ k u, Un u → ratO.le m (ratR.add (TA (qb k) u) (ratR.mul a (vk k))))
    (H : ∀ k, ∃ v, Un v ∧ ratO.le (TA (qb (k + 1)) v) (ratR.add m (ratR.mul b (vk (k + 1))))) : Step (ratR.add a b) := fun k u hu => by
  obtain ⟨v, hv, h⟩ := H k
  refine ⟨v, hv, ?_⟩
  have h1 := UVRec.to_sub ratR ratO _ _ (L k u hu)
  have h2 := UVRec.to_sub ratR ratO _ _ h
  have p := ratO.mul_nonneg _ _ hb (vk_nn (k + 1))
  rw [vk_four k] at h1 ⊢
  rw [show cN ratR 4 = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) from rfl] at h1 ⊢
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ h1 h2) (UVRec.nn_add ratR ratO _ _ p (UVRec.nn_add ratR ratO _ _ p p))) ?_
  lib_ring

end ClassStep

#print axioms ClassStep.spread
#print axioms ClassStep.step_small
#print axioms ClassStep.vk_four
#print axioms ClassStep.step_all
#print axioms ClassStep.low_rate
#print axioms ClassStep.of_rate
