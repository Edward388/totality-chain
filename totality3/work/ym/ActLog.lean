/-
  ym/ActLog — T45, UV2 step (d), explicit form: the mean Wilson action of SU(2) on every periodic box of Z^4 at integer coupling b.
    len_box      a box with s sites has 6 s plaquettes and 4 s links
    z_nn         Z(1) ≥ 0 at the odd orders 2m+1, 2 (b P)² ≤ m+1
    act_log      **b (P Z(1) − Z(W)) ≤ (98 + 4 v) L Z(1)** for b ≤ 2^v, 196 + 8 v ≤ 3 b, P plaquettes, L links, all large odd orders
  So the mean of Σ_p (1 − w_p) is at most (98 + 4 v) L / b with v about log_2 b: the plaquette fluctuation is O(log b / b) per link,
  with constants that do not depend on the volume.  Lean 4 core only, no axioms.
-/
import ym.ActBound
import ym.OddPos

namespace ActLog

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char LinkW WilsonMatch WilPart TorusSites

/-! ## counting -/

theorem lapp {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [lapp l m]
    lib_nat

theorem lmap {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lmap f l)

theorem lcat {A B : Type} (f : A → List B) (c : Nat) (h : ∀ a, (f a).length = c) : ∀ l : List A, (catL (l.map f)).length = l.length * c
  | [] => (Nat.zero_mul c).symm
  | a :: l => by
    show (f a ++ catL (l.map f)).length = (l.length + 1) * c
    rw [lapp, h a, lcat f c h l]
    lib_nat

theorem lloop : ∀ (n : Nat) (acc : List Nat), (List.range.loop n acc).length = n + acc.length
  | 0, acc => (Nat.zero_add _).symm
  | n + 1, acc => by
    show (List.range.loop n (n :: acc)).length = n + 1 + acc.length
    rw [lloop n (n :: acc)]
    show n + (acc.length + 1) = _
    lib_nat

theorem lco (H : Nat) : (coords H).length = 2 * H := (lmap _ _).trans (lloop (2 * H) [])

theorem lsites (H : Nat) : (sites H).length = 2 * H * (2 * H * (2 * H * (2 * H))) := by
  have a3 : ∀ a b c, (blk3 H a b c).length = 2 * H := fun a b c => (lmap _ _).trans (lco H)
  have a2 : ∀ a b, (blk2 H a b).length = 2 * H * (2 * H) := fun a b => (lcat _ _ (a3 a b) (coords H)).trans (by rw [lco])
  have a1 : ∀ a, (blk1 H a).length = 2 * H * (2 * H * (2 * H)) := fun a => (lcat _ _ (a2 a) (coords H)).trans (by rw [lco])
  rw [sites_eq, lcat _ _ a1, lco]

theorem lplaq (H : Nat) : ∀ l : List Site, (l.foldr (fun z acc => quads H z ++ acc) []).length = 6 * l.length
  | [] => rfl
  | z :: l => by
    show (quads H z ++ l.foldr (fun z acc => quads H z ++ acc) []).length = 6 * (l.length + 1)
    rw [lapp, lplaq H l, show (quads H z).length = 6 from rfl]
    lib_nat

/-- **a box with s sites has 6 s plaquettes and 4 s links** -/
theorem len_box (H : Nat) : (plaqL H).length = 6 * (sites H).length ∧ nLinks H = 4 * (sites H).length := by
  refine ⟨lplaq H (sites H), ?_⟩
  have p : ∀ x : Nat, x ^ 4 = 1 * x * x * x * x := fun _ => rfl
  rw [lsites]
  unfold nLinks
  rw [p]
  generalize 2 * H = x
  lib_nat

/-! ## the constants -/

theorem cN_pos (n : Nat) (h : 1 ≤ n) : YMChain.Pos ratR ratO (cN ratR n) := SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne n h

/-- b · loss ≤ 24 for b ≤ j -/
theorem bl_le (b j : Nat) (h : b ≤ j) : ratO.le (ratR.mul (cN ratR b) (loss j)) (cN ratR 24) := by
  obtain ⟨d, e⟩ := ConcHalf.le_ex b j h
  have a := loss_mul j
  rw [← HaarPos.cN_q, ← HaarPos.cN_q] at a
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO (cN ratR (4 * j + 98)) _ (cN_pos _ (Nat.succ_le_succ (Nat.zero_le _)))
  refine ratO.le_trans _ _ _ (B2Box.cN_nn ratR ratO one_nn (96 * d + 2352)) (R2aAbs.leq ratR ratO _ _ ?_)
  have n1 : cN ratR ((4 * j + 98) * 24) = cN ratR ((96 * d + 2352) + b * 96) := by
    rw [e]
    exact congrArg (cN ratR) (by lib_nat)
  rw [SU2CharExp.cN_mul ratR (4 * j + 98) 24, SU2Char.cN_add ratR (96 * d + 2352) (b * 96), SU2CharExp.cN_mul ratR b 96] at n1
  generalize cN ratR (4 * j + 98) = z at a n1 ⊢
  generalize cN ratR (96 * d + 2352) = y at n1 ⊢
  generalize cN ratR 24 = w at n1 ⊢
  generalize cN ratR 96 = q at a n1
  generalize cN ratR b = c at n1 ⊢
  generalize loss j = l at a ⊢
  refine Eq.trans (b := ratR.add (ratR.mul z w) (ratR.neg (ratR.mul c (ratR.mul z l)))) ?_ (by lib_ring)
  rw [n1, a]
  lib_ring

/-- **the partition function is nonnegative at the odd orders** -/
theorem z_nn (H b m : Nat) (hb : 1 ≤ b * (plaqL H).length) (hm : 2 * (b * (plaqL H).length * (b * (plaqL H).length)) ≤ m + 1) :
    ratO.le ratR.zero (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) (2 * m + 1)) := by
  have y := ActMean.bd_Y SU2 haarSU2 HaarOKSU2.haar_ok H (cN ratR b) (Nat.succ_pos 1) (B2Box.cN_nn ratR ratO one_nn b)
  rw [← SU2CharExp.cN_mul] at y
  have o := OddPos.odd_nn ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) one_nn HaarGenS.one_ne _ hb (Yc SU2 H (cN ratR b)) y m hm
  rw [z_eq SU2 haarSU2 HaarOKSU2.haar_ok H (cN ratR b) (2 * m + 1)] at o
  obtain ⟨f, ef⟩ := fact_pos (2 * m + 1)
  refine B2Box.nn_cancel ratR ratO _ _ ?_ o
  rw [ef, ← HaarPos.cN_q]
  exact cN_pos _ (Nat.succ_le_succ (Nat.zero_le _))

theorem p64 (v : Nat) : 2 * (2 ^ v + 23) + 1 ≤ 2 ^ (v + 6) := by
  obtain ⟨y, e⟩ := ConcHalf.le_ex 1 (2 ^ v) (OddPos.p_one 2 (Nat.le_succ 1) v)
  rw [OddPos.p_add 2 v 6, e]
  show 2 * (1 + y + 23) + 1 ≤ (1 + y) * 64
  rw [show 2 * (1 + y + 23) + 1 = 49 + 2 * y by lib_nat, show (1 + y) * 64 = 64 + 64 * y by lib_nat]
  exact Nat.add_le_add (by decide) (Nat.mul_le_mul (by decide) (Nat.le_refl y))

/-- the count behind both estimates -/
theorem cnt (s v b : Nat) (hs : 1 ≤ s) (hc : 196 + 8 * v ≤ 3 * b) :
    (24 * (6 * s) + (2 * (v + 6) * (4 * s) + 1)) + (24 * (6 * s) + (2 * (v + 6) * (4 * s) + 1)) ≤ (98 + 4 * v) * (4 * s) ∧
      (98 + 4 * v) * (4 * s) ≤ b * (6 * s) := by
  constructor
  · rw [show (24 * (6 * s) + (2 * (v + 6) * (4 * s) + 1)) + (24 * (6 * s) + (2 * (v + 6) * (4 * s) + 1)) = (384 * s + 16 * (v * s)) + 2 * 1 by lib_nat,
      show (98 + 4 * v) * (4 * s) = (384 * s + 16 * (v * s)) + 8 * s by lib_nat]
    exact Nat.add_le_add_left (Nat.mul_le_mul (by decide) hs) _
  · have a := Nat.mul_le_mul hc (Nat.le_refl (2 * s))
    rw [show (196 + 8 * v) * (2 * s) = (98 + 4 * v) * (4 * s) by lib_nat, show 3 * b * (2 * s) = b * (6 * s) by lib_nat] at a
    exact a

/-- **the mean Wilson action of SU(2) at integer coupling b is O(log b / b) per link, uniformly in the volume** -/
theorem act_log (H v b m : Nat) (hL : 1 ≤ nLinks H) (hb : 1 ≤ b) (hv : b ≤ 2 ^ v) (hc : 196 + 8 * v ≤ 3 * b)
    (hm : 2 * (b * (plaqL H).length * (b * (plaqL H).length)) ≤ m + 1)
    (hm2 : b * (plaqL H).length + b * (plaqL H).length + 2 * (v + 6) * nLinks H ≤ 2 * m + 2) :
    ratO.le (ratR.add (ratR.mul (ratR.mul (cN ratR b) (cN ratR (plaqL H).length)) (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) (2 * m + 1)))
        (ratR.neg (ratR.mul (cN ratR b) (ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) (2 * m + 1)))))
      (ratR.mul (cN ratR ((98 + 4 * v) * nLinks H)) (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) (2 * m + 1))) := by
  obtain ⟨eP, eL⟩ := len_box H
  have s1 : 1 ≤ (sites H).length := by
    rw [eL] at hL
    cases e : (sites H).length with
    | zero =>
      rw [e] at hL
      exact absurd hL (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have P1 : 1 ≤ (plaqL H).length := by
    rw [eP]
    exact Nat.le_trans s1 (by
      have q := Nat.mul_le_mul (show 1 ≤ 6 by decide) (Nat.le_refl (sites H).length)
      rw [Nat.one_mul] at q
      exact q)
  have bP : 1 ≤ b * (plaqL H).length := Nat.mul_le_mul hb P1
  have zn := z_nn H b m bP hm
  have c := cnt (sites H).length v b s1 hc
  rw [← eP, ← eL] at c
  have x1 : ratO.le (ratR.add (ratR.mul (ratR.mul (cN ratR b) (cN ratR (plaqL H).length)) (loss (2 ^ v))) (cN ratR (2 * (v + 6) * nLinks H + 1)))
      (cN ratR (24 * (plaqL H).length + (2 * (v + 6) * nLinks H + 1))) := by
    rw [SU2Char.cN_add _ (24 * (plaqL H).length), SU2CharExp.cN_mul _ 24]
    refine ratO.add_le_add _ _ _ _ ?_ (ratO.le_refl _)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_le_mul_right _ _ _ (bl_le b (2 ^ v) hv) (B2Box.cN_nn ratR ratO one_nn (plaqL H).length))
    generalize cN ratR (plaqL H).length = p
    generalize loss (2 ^ v) = l
    lib_ring
  have x2 := ratO.add_le_add _ _ _ _ x1 x1
  rw [← SU2Char.cN_add] at x2
  have x3 := ratO.le_trans _ _ _ x2 (SU2CharExp.cN_mono ratR ratO one_nn _ _ c.1)
  have x4 := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ x3 (SU2CharExp.cN_mono ratR ratO one_nn _ _ c.2))
  rw [SU2CharExp.cN_mul _ b] at x4
  obtain ⟨t, et⟩ := ConcHalf.le_ex 1 (b * (plaqL H).length + b * (plaqL H).length) (Nat.le_trans bP (Nat.le_add_right _ _))
  obtain ⟨r, er⟩ := ConcHalf.le_ex _ _ hm2
  have A := ActBound.act_bound H (cN ratR b) (B2Box.cN_nn ratR ratO one_nn b) (2 ^ v) (v + 6) m (t + r) (p64 v) (by
      rw [er, et]
      lib_nat) (by
      have hh := LinkWSU2.hq2
      apply VThetaLo.le_of_sub_nn ratR ratO
      apply B2Box.nn_cancel ratR ratO (cN ratR 2) _ (cN_pos 2 (Nat.le_succ 1))
      refine ratO.le_trans _ _ _ x4 (R2aAbs.leq ratR ratO _ _ ?_)
      show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _
      generalize ratR.add (ratR.mul (ratR.mul (cN ratR b) (cN ratR (plaqL H).length)) (loss (2 ^ v))) (cN ratR (2 * (v + 6) * nLinks H + 1)) = x
      generalize ratR.mul (cN ratR b) (cN ratR (plaqL H).length) = y
      generalize LinkWSU2.hq = q at hh ⊢
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.add q q) y) (ratR.neg (ratR.add x x))) ?_ (by lib_ring)
      rw [hh]
      lib_ring) (by
      rw [← SU2CharExp.cN_mul, ← SU2Char.cN_add]
      apply SU2CharExp.cN_mono ratR ratO one_nn
      rw [et, show 1 + t = t + 0 + 1 by lib_nat]
      exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.zero_le r) t))
  exact ratO.le_trans _ _ _ A (ratO.mul_le_mul_right _ _ _ x3 zn)

end ActLog

#print axioms ActLog.len_box
#print axioms ActLog.bl_le
#print axioms ActLog.z_nn
#print axioms ActLog.cnt
#print axioms ActLog.act_log
