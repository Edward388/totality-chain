/-
  ym/MKDecFlow — T45, MK-dec step M3: from a one-step gain of the two-slope reference list to strong coupling after finitely many steps.
  T p N is the two-slope list (ym/MonoRef): u-ratios p^(2k+3) up to the level L, then ratio-of-ratios b = p0² (parallel to the
  heat line), cut after the level N + 2.
    StepGain   for every p ≤ p0 and every long enough N: one Migdal–Kadanoff step of T p N is ≼_LR T (θ p) (4N + 6)
    t_good     T p N is v-good with a_n nonincreasing, for every 0 < p ≤ p0 ≤ 1
    flow_ref   StepGain ⇒ the flow X_k of any X ≼_LR T p0 N0 in the class stays ≼_LR T (θ^k p0) N_k
    enter      StepGain with θ < 1 ⇒ for every ε > 0 some step has x_1 ≤ 2 ε x_0
  Status: StepGain is a hypothesis here.  It is the open part of MK-dec (steps M1, M2); only double-precision runs support it
  (work/cert/A/mkdec/twotail.py).  This file proves the implication.  Lean 4 core only, no axioms.
-/
import ym.MonoRef
import ym.FlowAll
import ym.FlowCmp

namespace MKDecFlow

open YMChain LinkIntegral SU2Char UVRec HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the two-slope list -/
def T (b : R) (L : Nat) (p : R) (N : Nat) : List R :=
  MonoRef.refL K (K.mul (K.mul p p) p) (MonoRef.step (K.mul p p) b L) N

/-- **the one-step gain** (hypothesis of this file) -/
def StepGain (F : OField.OF K O) (p0 : R) (L : Nat) (θ : R) : Prop :=
  ∀ (p : R) (N : Nat), O.le K.zero p → p ≠ K.zero → O.le p p0 → L ≤ N → FlowAll.Long K O (K.mul p0 p0) (N + 1) →
    FlowCmp.Below K O (FlowStep.mk K O F (T K (K.mul p0 p0) L p N) (N + 1)) (T K (K.mul p0 p0) L (K.mul θ p) (4 * N + 6))

theorem mul_mono (a b c d : R) (ha : O.le K.zero a) (hd : O.le K.zero d) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have w := TMZ.nn_add K O _ _ (O.mul_nonneg _ _ ha (to_sub K O _ _ hcd)) (O.mul_nonneg _ _ (to_sub K O _ _ hab) hd)
  exact of_cert K O _ _ _ w (by lib_ring)

theorem mul_le_one (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (ha1 : O.le a K.one) (hb1 : O.le b K.one) :
    O.le (K.mul a b) K.one :=
  O.le_trans _ _ _ (mul_mono K O a K.one b K.one ha h1 ha1 hb1) (TripleE.le_of_eq' K O _ _ (by lib_ring))

theorem len_T (b : R) (L : Nat) (p : R) (N : Nat) : (T K b L p N).length = N + 1 + 2 := MonoRef.len_refL K _ _ N

/-- **the two-slope lists are in the flow class** -/
theorem t_good (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (p0 p : R) (L N : Nat) (hp : O.le K.zero p)
    (hpn : p ≠ K.zero) (hpp : O.le p p0) (hp1 : O.le p0 K.one) (hLN : L ≤ N) (hl : FlowAll.Long K O (K.mul p0 p0) (N + 1)) :
    L1Full.Good K O (T K (K.mul p0 p0) L p N) ∧ FlowStep.ANoninc K O (T K (K.mul p0 p0) L p N) := by
  have p0n := O.le_trans _ _ _ hp hpp
  have pne : p0 ≠ K.zero := fun e => hpn (O.le_antisymm _ _ (by rw [← e]; exact hpp) hp)
  have a0 := O.mul_nonneg _ _ hp hp
  have ab := mul_mono K O p p0 p p0 hp p0n hpp hpp
  have b1 := mul_le_one K O h1 p0 p0 p0n hp1 hp1
  have a1 := O.le_trans _ _ _ ab b1
  have ane := FlowStep.mul_ne K O F h10 _ _ hpn hpn
  have r0 := O.mul_nonneg _ _ a0 hp
  constructor
  · refine MonoRef.two_good K O F h1 h10 _ _ _ L N r0 (FlowStep.mul_ne K O F h10 _ _ ane hpn) a0 ane
      (FlowStep.mul_ne K O F h10 _ _ pne pne) ab b1 ?_ hl hLN
    refine TripleE.le_of_eq' K O _ _ ?_
    show _ = K.mul (K.mul (K.mul K.one (K.mul p p)) (K.mul p p)) (K.mul p p)
    lib_ring
  · refine MonoRef.mono_anon K O h1 _ _ N r0 (mul_le_one K O h1 _ _ a0 a1 (O.le_trans _ _ _ hpp hp1)) ?_ ?_
    · intro k
      cases MonoRef.step_or (K.mul p p) (K.mul p0 p0) L k with
      | inl e => rw [e]; exact a0
      | inr e => rw [e]; exact O.mul_nonneg _ _ p0n p0n
    · intro k
      cases MonoRef.step_or (K.mul p p) (K.mul p0 p0) L k with
      | inl e => rw [e]; exact a1
      | inr e => rw [e]; exact b1

/-- ≼_LR is transitive -/
theorem below_trans (X Y Z : List R) (h : FlowCmp.Below K O X Y) (h' : FlowCmp.Below K O Y Z) : FlowCmp.Below K O X Z := by
  obtain ⟨g, gd, gn, gx⟩ := h
  obtain ⟨f, fd, fn, fx⟩ := h'
  refine ⟨fun m => K.mul (f m) (g m), fun m => mul_mono K O _ _ _ _ (fn _) (gn _) (fd m) (gd m),
    fun m => O.mul_nonneg _ _ (fn m) (gn m), fun k => ?_⟩
  show co K X k = K.mul (co K Z k) (K.mul (f k) (g k))
  rw [gx k, fx k]
  lib_ring

/-- the levels N_k of the reference lists -/
def lev (N0 : Nat) : Nat → Nat
  | 0 => N0
  | k + 1 => 4 * lev N0 k + 6

theorem lev_ge (N0 : Nat) : ∀ k, N0 ≤ lev N0 k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have a : ∀ x : Nat, x ≤ 4 * x + 6 := fun x => Nat.le_trans (Nat.le_add_right x (3 * x + 6)) (Nat.le_of_eq (by lib_nat))
    exact Nat.le_trans (lev_ge N0 k) (a _)

theorem itM_lev (N0 : Nat) : ∀ k, FlowIter.itM (N0 + 1) k = lev N0 k + 1
  | 0 => rfl
  | k + 1 => by
    show 4 * FlowIter.itM (N0 + 1) k + 3 = 4 * lev N0 k + 6 + 1
    rw [itM_lev N0 k]
    lib_nat

theorem pk_facts (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (p0 θ : R) (hp0 : O.le K.zero p0)
    (hpn : p0 ≠ K.zero) (hθ : O.le K.zero θ) (hθn : θ ≠ K.zero) (hθ1 : O.le θ K.one) :
    ∀ k, O.le K.zero (K.mul (pwR K θ k) p0) ∧ K.mul (pwR K θ k) p0 ≠ K.zero ∧ O.le (K.mul (pwR K θ k) p0) p0 := by
  intro k
  have w := AreaLower.pw_nn K O θ hθ h1 k
  have ne : ∀ j, pwR K θ j ≠ K.zero := by
    intro j
    induction j with
    | zero => exact h10
    | succ j ih => exact FlowStep.mul_ne K O F h10 _ _ ih hθn
  refine ⟨O.mul_nonneg _ _ w hp0, FlowStep.mul_ne K O F h10 _ _ (ne k) hpn, ?_⟩
  exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (Tail.pw_le_one K O h1 θ hθ hθ1 k) hp0)
    (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- **the flow stays below the moving reference** -/
theorem flow_ref (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (p0 θ : R) (L N0 : Nat)
    (hp0 : O.le K.zero p0) (hpn : p0 ≠ K.zero) (hp1 : O.le p0 K.one) (hθ : O.le K.zero θ) (hθn : θ ≠ K.zero) (hθ1 : O.le θ K.one)
    (hLN : L ≤ N0) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul p0 p0)))) (hl : FlowAll.Long K O (K.mul p0 p0) (N0 + 1))
    (hG : StepGain K O F p0 L θ) (X : List R) (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X)
    (hXl : X.length = N0 + 1 + 2) (hb : FlowCmp.Below K O X (T K (K.mul p0 p0) L p0 N0)) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F X (N0 + 1) k) ∧ FlowStep.ANoninc K O (FlowIter.itX K O F X (N0 + 1) k) ∧
      (FlowIter.itX K O F X (N0 + 1) k).length = lev N0 k + 1 + 2 ∧
      FlowCmp.Below K O (FlowIter.itX K O F X (N0 + 1) k) (T K (K.mul p0 p0) L (K.mul (pwR K θ k) p0) (lev N0 k))
  | 0 => by
    refine ⟨hXg, hXa, hXl, ?_⟩
    have e : K.mul (pwR K θ 0) p0 = p0 := by
      show K.mul K.one p0 = p0
      lib_ring
    rw [e]
    exact hb
  | k + 1 => by
    have ⟨xg, xa, xl, xb⟩ := flow_ref F h1 h10 p0 θ L N0 hp0 hpn hp1 hθ hθn hθ1 hLN hd hl hG X hXg hXa hXl hb k
    have ⟨q0, qn, q1⟩ := pk_facts K O F h1 h10 p0 θ hp0 hpn hθ hθn hθ1 k
    have hLk := Nat.le_trans hLN (lev_ge N0 k)
    have lk := FlowAll.long_mono K O h1 _ hd _ _ (Nat.succ_le_succ (lev_ge N0 k)) hl
    have ⟨tg, ta⟩ := t_good K O F h1 h10 p0 _ L (lev N0 k) q0 qn q1 hp1 hLk lk
    have fx := FlowStep.flow_step K O F h1 h10 _ xg _ xl xa
    have c := FlowCmp.mk_cmp K O F h1 h10 _ _ xg tg _ xl (len_T K _ _ _ _) ta xb
    have g := hG _ (lev N0 k) q0 qn q1 hLk lk
    have e : K.mul (pwR K θ (k + 1)) p0 = K.mul θ (K.mul (pwR K θ k) p0) := by
      show K.mul (K.mul (pwR K θ k) θ) p0 = _
      lib_ring
    show L1Full.Good K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)) ∧
      FlowStep.ANoninc K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)) ∧
      (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)).length = 4 * lev N0 k + 6 + 1 + 2 ∧
      FlowCmp.Below K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k))
        (T K (K.mul p0 p0) L (K.mul (pwR K θ (k + 1)) p0) (4 * lev N0 k + 6))
    rw [itM_lev, e]
    exact ⟨fx.1, fx.2, FlowStep.len_mk K O F _ _, below_trans K O _ _ _ c g⟩

/-- the first ratio of a list below T p N: x_1 ≤ 2 p³ x_0 (L ≥ 0 arbitrary) -/
theorem first_ratio (h1 : O.le K.zero K.one) (b : R) (L : Nat) (p : R) (N : Nat) (hp : O.le K.zero p) (X : List R)
    (h : FlowCmp.Below K O X (T K b L p N)) :
    O.le (co K X 1) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul p p) p) (co K X 0))) := by
  obtain ⟨g, gd, gn, gx⟩ := h
  have r0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hp hp) hp
  have e0 : co K (T K b L p N) 0 = K.one := by
    unfold T
    rw [MonoRef.co_refL, MonoRef.cut_lt K _ _ _ (Nat.zero_lt_succ _), TuranAll.suc, TuranAll.cN0]
    show K.mul (K.add K.zero K.one) K.one = K.one
    lib_ring
  have e1 : co K (T K b L p N) 1 = K.mul (K.add K.one K.one) (K.mul (K.mul p p) p) := by
    unfold T
    rw [MonoRef.co_refL, MonoRef.cut_lt K _ _ _ (Nat.succ_lt_succ (Nat.zero_lt_succ _)), TuranAll.suc, TuranAll.suc, TuranAll.cN0]
    show K.mul (K.add (K.add K.zero K.one) K.one) (K.mul (K.mul (K.mul p p) p) K.one) = _
    lib_ring
  rw [gx 0, gx 1, e0, e1]
  have d : O.le (g 1) (g 0) := gd 0
  have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ h1 h1) r0) (to_sub K O _ _ d)
  exact of_cert K O _ _ _ w (by lib_ring)

/-- powers of θ < 1 become small -/
theorem pw_small (h1 : O.le K.zero K.one)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (θ ε : R) (hθ : O.le K.zero θ)
    (hd : YMChain.Pos K O (K.add K.one (K.neg θ))) (hε : YMChain.Pos K O ε) : ∃ n, O.le (pwR K θ n) ε := by
  have p := B2Box.pos_mul K O _ _ hε hd
  obtain ⟨n, hn⟩ := harch _ K.one p.1 p.2
  refine ⟨n, ?_⟩
  cases O.le_total (pwR K θ n) ε with
  | inl h => exact h
  | inr h =>
    refine absurd ?_ hn
    have c := SU2CharExp.cN_nn K O h1 n
    have b := TuranSeg.bern K O h1 θ (K.add K.one (K.neg θ)) hθ hd.1 (by lib_ring) n
    have s := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ c hd.1)
    have t := AreaLower.pw_nn K O θ hθ h1 n
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ ?_ b))
    · lib_ring
    · exact of_cert K O _ _ _ t (by lib_ring)

/-- **strong coupling after finitely many steps**, given the one-step gain with a fixed θ < 1 -/
theorem enter (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (p0 θ : R) (L N0 : Nat)
    (hp0 : O.le K.zero p0) (hpn : p0 ≠ K.zero) (hp1 : O.le p0 K.one) (hθ : O.le K.zero θ) (hθn : θ ≠ K.zero)
    (hθd : YMChain.Pos K O (K.add K.one (K.neg θ)))
    (hLN : L ≤ N0) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul p0 p0)))) (hl : FlowAll.Long K O (K.mul p0 p0) (N0 + 1))
    (hG : StepGain K O F p0 L θ) (X : List R) (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X)
    (hXl : X.length = N0 + 1 + 2) (hb : FlowCmp.Below K O X (T K (K.mul p0 p0) L p0 N0)) (ε : R) (hε : YMChain.Pos K O ε) :
    ∃ k, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) 1)
      (K.mul (K.add K.one K.one) (K.mul ε (co K (FlowIter.itX K O F X (N0 + 1) k) 0))) := by
  have hθ1 : O.le θ K.one := of_sub K O _ _ hθd.1
  obtain ⟨k, hk⟩ := pw_small K O h1 harch θ ε hθ hθd hε
  refine ⟨k, ?_⟩
  have ⟨xg, _, _, xb⟩ := flow_ref K O F h1 h10 p0 θ L N0 hp0 hpn hp1 hθ hθn hθ1 hLN hd hl hG X hXg hXa hXl hb k
  have ⟨q0, _, q1⟩ := pk_facts K O F h1 h10 p0 θ hp0 hpn hθ hθn hθ1 k
  have r := first_ratio K O h1 _ L _ _ q0 _ xb
  have w := AreaLower.pw_nn K O θ hθ h1 k
  have qk : O.le (K.mul (pwR K θ k) p0) (pwR K θ k) :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ w h1 (O.le_refl _) hp1) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have ql := O.le_trans _ _ _ q1 hp1
  have sq := mul_le_one K O h1 _ _ q0 ql ql
  have cube : O.le (K.mul (K.mul (K.mul (pwR K θ k) p0) (K.mul (pwR K θ k) p0)) (K.mul (pwR K θ k) p0)) ε :=
    O.le_trans _ _ _ (mul_mono K O _ K.one _ (pwR K θ k) (O.mul_nonneg _ _ q0 q0) w sq qk)
      (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hk)
  refine O.le_trans _ _ _ r ?_
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ h1 h1) (O.mul_nonneg _ _ (to_sub K O _ _ cube) (xg.1 0))) (by lib_ring)

end MKDecFlow

#print axioms MKDecFlow.mul_mono
#print axioms MKDecFlow.mul_le_one
#print axioms MKDecFlow.len_T
#print axioms MKDecFlow.t_good
#print axioms MKDecFlow.below_trans
#print axioms MKDecFlow.lev_ge
#print axioms MKDecFlow.itM_lev
#print axioms MKDecFlow.pk_facts
#print axioms MKDecFlow.flow_ref
#print axioms MKDecFlow.first_ratio
#print axioms MKDecFlow.pw_small
#print axioms MKDecFlow.enter
