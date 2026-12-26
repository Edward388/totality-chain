/-
  ym/SymDouble — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the least action on the symmetric box does not decrease under doubling.
  ym/ActDouble for the boxes 2^k, 2^k, 2^k, 2^k.
    en_nx     two fine steps are one coarse step
    so_sum    the 16 coarse boxes cover the fine box once
    sum16     the sum of the 16 coarse actions is at most 16 times the fine action
    act_up    **if the action of every field of unit quaternions on the box k is at least m, the same holds on the box k + 1**
    act_all   the same on all boxes k + j: a bound proved on one box holds on all larger ones
    base      the instance m = 2, from the box k = 0 on
  Status: a bound better than 2 on one box is not proved here.
  Lean 4 core only, no axioms.
-/
import ym.ActDouble
import ym.SymLow

namespace SymDouble

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing TwistBox
open TwistGap (H4 qm qc qn)
open SheetSum (df qo)
open RectStokes (qs pa pb pq sg1 sg2 sd1 sd2 lp)
open RpPlaq (sl sl_ext sl_add sl_swap sl_rg pls_all sum_inc)
open SU2Char (cN cN_add)
open BoxFlux (itr pr pr_ext FF sl_le sl_mul sl_con sg_sq)
open GBox (nx InS stG stG_in)
open GainBox (qb)
open ActDouble (D T3 pm di dt ds so so_le so_con four xsq)
open SymLow (sh sh_nx nx_comm nest sum_sh PL TA PL_un)

/-! ## sites -/

/-- the fine site of the coarse site z for the offset o -/
def En (k : Nat) (o z : St) : St := (D (pm k) o.1 z.1, D (pm k) o.2.1 z.2.1, D (pm k) o.2.2.1 z.2.2.1, D (pm k) o.2.2.2 z.2.2.2)

/-- **two fine steps are one coarse step** -/
theorem en_nx (k : Nat) (o z : St) (hz : InS (qb k) z) : ∀ μ, nx (qb (k + 1)) (nx (qb (k + 1)) (En k o z) μ) μ = En k o (nx (qb k) z μ)
  | 0 => congrArg (fun a => ((a, (En k o z).2) : St)) (di k o.1 z.1 hz.1)
  | 1 => congrArg (fun a => (((En k o z).1, a, (En k o z).2.2) : St)) (di k o.2.1 z.2.1 hz.2.1)
  | 2 => congrArg (fun a => (((En k o z).1, (En k o z).2.1, a, (En k o z).2.2.2) : St)) (di k o.2.2.1 z.2.2.1 hz.2.2.1)
  | _ + 3 => congrArg (fun a => (((En k o z).1, (En k o z).2.1, (En k o z).2.2.1, a) : St)) (di k o.2.2.2 z.2.2.2 hz.2.2.2)

/-- **the 16 coarse boxes cover the fine box once** -/
theorem so_sum (k : Nat) (g : St → Q) : so (fun o => sl (fun z => g (En k o z)) (stG (qb k))) = sl g (stG (qb (k + 1))) := by
  rw [nest (qb (k + 1)) g]
  unfold so
  -- the last coordinate
  have l4 : ∀ G : Nat → Nat → Nat → Nat → Q,
      sl (fun o => sl (fun a => sl (fun b => sl (fun c => sl (fun d => G a b c (D (pm k) o d)) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) (rg 2)
        = sl (fun a => sl (fun b => sl (fun c => sl (fun d => G a b c d) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k)) := fun G =>
    (sl_swap _ _ _).trans (sl_ext _ _ _ (fun a _ => (sl_swap _ _ _).trans (sl_ext _ _ _ (fun b _ => (sl_swap _ _ _).trans (sl_ext _ _ _ (fun c _ => ds k (G a b c)))))))
  have l3 : ∀ G : Nat → Nat → Nat → Q,
      sl (fun o => sl (fun a => sl (fun b => sl (fun c => G a b (D (pm k) o c)) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) (rg 2)
        = sl (fun a => sl (fun b => sl (fun c => G a b c) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k)) := fun G =>
    (sl_swap _ _ _).trans (sl_ext _ _ _ (fun a _ => (sl_swap _ _ _).trans (sl_ext _ _ _ (fun b _ => ds k (G a b)))))
  have l2 : ∀ G : Nat → Nat → Q,
      sl (fun o => sl (fun a => sl (fun b => G a (D (pm k) o b)) (rg (2 ^ k))) (rg (2 ^ k))) (rg 2)
        = sl (fun a => sl (fun b => G a b) (rg (2 ^ (k + 1)))) (rg (2 ^ k)) := fun G =>
    (sl_swap _ _ _).trans (sl_ext _ _ _ (fun a _ => ds k (G a)))
  refine Eq.trans (sl_ext _ (fun o1 => sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (D (pm k) o1 a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) _ (fun o1 _ => ?_)) ?_
  · refine Eq.trans (sl_ext _ (fun o2 => sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (D (pm k) o1 a, D (pm k) o2 b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) _ (fun o2 _ => ?_)) ?_
    · refine Eq.trans (sl_ext _ (fun o3 => sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (D (pm k) o1 a, D (pm k) o2 b, D (pm k) o3 c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) _ (fun o3 _ => ?_)) ?_
      · refine Eq.trans (sl_ext _ _ _ (fun o4 _ => nest (qb k) _)) ?_
        exact l4 (fun a b c d => g (D (pm k) o1 a, D (pm k) o2 b, D (pm k) o3 c, d))
      · exact l3 (fun a b c => sl (fun d => g (D (pm k) o1 a, D (pm k) o2 b, c, d)) (rg (2 ^ (k + 1))))
    · exact l2 (fun a b => sl (fun c => sl (fun d => g (D (pm k) o1 a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1))))
  · exact ds k (fun a => sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1))))

/-! ## signs -/

/-- **the coarse sign is the product of the four fine signs** -/
theorem sign2 (k : Nat) (o z : St) (hz : InS (qb k) z) : ∀ p, p ∈ pls →
    pr (fun i => pr (fun j => sg FF (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p) 2) 2 = sg FF z p := by
  have E : ∀ (p : Nat × Nat) (S T a b : Nat) (za zb : Bool), T3 (Nat.beq a 0) (Nat.beq (inc S a) 0) (Nat.beq (co z p.1) 0) → T3 (Nat.beq b 0) (Nat.beq (inc T b) 0) (Nat.beq (co z p.2) 0) →
      (∀ i j, co (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p.1 = itr S i a) →
      (∀ i j, co (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p.2 = itr T j b) →
      pr (fun i => pr (fun j => sg FF (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p) 2) 2 = sg FF z p := fun p S T a b _ _ ha hb h1 h2 => by
    refine Eq.trans (pr_ext _ _ 2 (fun i _ => pr_ext _ (fun j => BoxFlux.sgn (inF p FF && (Nat.beq (itr S i a) 0 && Nat.beq (itr T j b) 0))) 2 (fun j _ => ?_))) ?_
    · show BoxFlux.sgn (inF p FF && (Nat.beq (co (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p.1) 0 && Nat.beq (co (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p.2) 0)) = _
      rw [h1, h2]
    · exact (four _ _ _ _).trans (congrArg BoxFlux.sgn (xsq (inF p FF) _ _ _ _ _ _ ha hb))
  have t0 := dt k o.1 z.1 hz.1
  have t1 := dt k o.2.1 z.2.1 hz.2.1
  have t2 := dt k o.2.2.1 z.2.2.1 hz.2.2.1
  have t3 := dt k o.2.2.2 z.2.2.2 hz.2.2.2
  exact pls_all (fun p => pr (fun i => pr (fun j => sg FF (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i (En k o z))) p) 2) 2 = sg FF z p)
    (E (0, 1) _ _ _ _ true true t0 t1 (fun i j => by show co (sh (qb (k + 1)) 1 j (sh (qb (k + 1)) 0 i (En k o z))) 0 = _; rw [SymLow.sh1, SymLow.sh0]; rfl) (fun i j => by show co (sh (qb (k + 1)) 1 j (sh (qb (k + 1)) 0 i (En k o z))) 1 = _; rw [SymLow.sh1, SymLow.sh0]; rfl))
    (E (0, 2) _ _ _ _ true true t0 t2 (fun i j => by show co (sh (qb (k + 1)) 2 j (sh (qb (k + 1)) 0 i (En k o z))) 0 = _; rw [SymLow.sh2, SymLow.sh0]; rfl) (fun i j => by show co (sh (qb (k + 1)) 2 j (sh (qb (k + 1)) 0 i (En k o z))) 2 = _; rw [SymLow.sh2, SymLow.sh0]; rfl))
    (E (0, 3) _ _ _ _ true true t0 t3 (fun i j => by show co (sh (qb (k + 1)) 3 j (sh (qb (k + 1)) 0 i (En k o z))) 0 = _; rw [SymLow.sh3, SymLow.sh0]; rfl) (fun i j => by show co (sh (qb (k + 1)) 3 j (sh (qb (k + 1)) 0 i (En k o z))) 3 = _; rw [SymLow.sh3, SymLow.sh0]; rfl))
    (E (1, 2) _ _ _ _ true true t1 t2 (fun i j => by show co (sh (qb (k + 1)) 2 j (sh (qb (k + 1)) 1 i (En k o z))) 1 = _; rw [SymLow.sh2, SymLow.sh1]; rfl) (fun i j => by show co (sh (qb (k + 1)) 2 j (sh (qb (k + 1)) 1 i (En k o z))) 2 = _; rw [SymLow.sh2, SymLow.sh1]; rfl))
    (E (1, 3) _ _ _ _ true true t1 t3 (fun i j => by show co (sh (qb (k + 1)) 3 j (sh (qb (k + 1)) 1 i (En k o z))) 1 = _; rw [SymLow.sh3, SymLow.sh1]; rfl) (fun i j => by show co (sh (qb (k + 1)) 3 j (sh (qb (k + 1)) 1 i (En k o z))) 3 = _; rw [SymLow.sh3, SymLow.sh1]; rfl))
    (E (2, 3) _ _ _ _ true true t2 t3 (fun i j => by show co (sh (qb (k + 1)) 3 j (sh (qb (k + 1)) 2 i (En k o z))) 2 = _; rw [SymLow.sh3, SymLow.sh2]; rfl) (fun i j => by show co (sh (qb (k + 1)) 3 j (sh (qb (k + 1)) 2 i (En k o z))) 3 = _; rw [SymLow.sh3, SymLow.sh2]; rfl))

/-! ## the coarse field -/

section
variable (k : Nat) (u : St → Nat → H4 Q)

/-- the coarse field -/
def cg (o z : St) (μ : Nat) : H4 Q := qm ratR (u (En k o z) μ) (u (nx (qb (k + 1)) (En k o z) μ) μ)

/-- the action of the four fine plaquettes on a coarse one -/
def R2 (x : St) (p : Nat × Nat) : Q := sl (fun i => sl (fun j => df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p)) (rg 2)) (rg 2)

variable (hu : ∀ z μ, qn ratR (u z μ) = ratR.one)

include hu in
theorem cg_un (o z : St) (μ : Nat) : qn ratR (cg k u o z μ) = ratR.one := RectStokes.un_mul ratR _ _ (hu _ _) (hu _ _)

include hu in
/-- **the coarse plaquette against its four fine ones** -/
theorem sec2 (o z : St) (hz : InS (qb k) z) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (df ratR (PL (qb k) (cg k u o) z p)) (ratR.mul (cN ratR 4) (R2 k u (En k o z) p)) := by
  let x := En k o z
  let a : Nat → Nat → H4 Q := fun i j => u (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p.1
  let b : Nat → Nat → H4 Q := fun i j => u (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p.2
  let s : Nat → Nat → Q := fun i j => sg FF (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p
  have r := RectStokes.rect_df ratR a b s (fun _ _ => hu _ _) (fun _ _ => hu _ _) (fun _ _ => sg_sq _ _) ratO 2 2
  have e1 : sg2 ratR s 2 2 = sg FF z p := by
    refine Eq.trans ?_ (sign2 k o z hz p hp)
    show ratR.mul (ratR.mul (ratR.mul ratR.one (s 1 0)) (s 1 1)) (ratR.mul (ratR.mul (ratR.mul ratR.one (s 0 0)) (s 0 1)) ratR.one)
      = ratR.mul (ratR.mul ratR.one (ratR.mul (ratR.mul ratR.one (s 0 0)) (s 0 1))) (ratR.mul (ratR.mul ratR.one (s 1 0)) (s 1 1))
    generalize s 0 0 = s00
    generalize s 0 1 = s01
    generalize s 1 0 = s10
    generalize s 1 1 = s11
    lib_ring
  have q : ∀ i j, pq ratR a b s i j = PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p := fun i j => by
    show qs ratR _ (qm ratR (qm ratR (qm ratR _ (u (sh (qb (k + 1)) p.2 j (nx (qb (k + 1)) (sh (qb (k + 1)) p.1 i x) p.1)) p.2)) _) _) = _
    rw [sh_nx (qb (k + 1)) p.1 p.2 (nx_comm (qb (k + 1)) p hp)]
    rfl
  have e2 : sd2 ratR a b s 2 2 = R2 k u x p := by
    show ratR.add (ratR.add (ratR.add ratR.zero (df ratR (pq ratR a b s 1 0))) (df ratR (pq ratR a b s 1 1))) (ratR.add (ratR.add (ratR.add ratR.zero (df ratR (pq ratR a b s 0 0))) (df ratR (pq ratR a b s 0 1))) ratR.zero) = _
    rw [q, q, q, q]
    show _ = ratR.add (ratR.add (df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 1 (sh (qb (k + 1)) p.1 1 x)) p)) (ratR.add (df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 0 (sh (qb (k + 1)) p.1 1 x)) p)) ratR.zero))
      (ratR.add (ratR.add (df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 1 (sh (qb (k + 1)) p.1 0 x)) p)) (ratR.add (df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 0 (sh (qb (k + 1)) p.1 0 x)) p)) ratR.zero)) ratR.zero)
    generalize df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 1 (sh (qb (k + 1)) p.1 1 x)) p) = d11
    generalize df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 0 (sh (qb (k + 1)) p.1 1 x)) p) = d10
    generalize df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 1 (sh (qb (k + 1)) p.1 0 x)) p) = d01
    generalize df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 0 (sh (qb (k + 1)) p.1 0 x)) p) = d00
    lib_ring
  have m1 : sh (qb (k + 1)) p.1 2 x = En k o (nx (qb k) z p.1) := en_nx k o z hz p.1
  have m2 : sh (qb (k + 1)) p.2 2 x = En k o (nx (qb k) z p.2) := en_nx k o z hz p.2
  have e3 : lp ratR a b 2 2 = qm ratR (qm ratR (qm ratR (cg k u o z p.1) (cg k u o (nx (qb k) z p.1) p.2)) (qc ratR (cg k u o (nx (qb k) z p.2) p.1))) (qc ratR (cg k u o z p.2)) := by
    have h1 : pa ratR a 0 2 = cg k u o z p.1 := by
      show qm ratR (qm ratR (qo ratR) (u x p.1)) (u (nx (qb (k + 1)) x p.1) p.1) = _
      rw [RectStokes.one_qm]
      rfl
    have h2 : pb ratR b 2 2 = cg k u o (nx (qb k) z p.1) p.2 := by
      show qm ratR (qm ratR (qo ratR) (u (sh (qb (k + 1)) p.1 2 x) p.2)) (u (nx (qb (k + 1)) (sh (qb (k + 1)) p.1 2 x) p.2) p.2) = _
      rw [RectStokes.one_qm, m1]
      rfl
    have h3 : pa ratR a 2 2 = cg k u o (nx (qb k) z p.2) p.1 := by
      show qm ratR (qm ratR (qo ratR) (u (sh (qb (k + 1)) p.2 2 x) p.1)) (u (sh (qb (k + 1)) p.2 2 (nx (qb (k + 1)) x p.1)) p.1) = _
      rw [RectStokes.one_qm, sh_nx (qb (k + 1)) p.1 p.2 (nx_comm (qb (k + 1)) p hp), m2]
      rfl
    have h4 : pb ratR b 0 2 = cg k u o z p.2 := by
      show qm ratR (qm ratR (qo ratR) (u x p.2)) (u (nx (qb (k + 1)) x p.2) p.2) = _
      rw [RectStokes.one_qm]
      rfl
    unfold lp
    rw [h1, h2, h3, h4]
  rw [e1, e2, e3] at r
  exact r

/-- the sum of the fine sections over the fine box -/
theorem sum_R2 (p : Nat × Nat) : sl (fun x => R2 k u x p) (stG (qb (k + 1))) = ratR.mul (cN ratR 4) (sl (fun z => df ratR (PL (qb (k + 1)) u z p)) (stG (qb (k + 1)))) := by
  unfold R2
  refine (sl_swap (fun (x : St) (i : Nat) => sl (fun j => df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p)) (rg 2)) (rg 2) (stG (qb (k + 1)))).trans ?_
  refine (sl_ext _ (fun _ => ratR.mul (cN ratR 2) (sl (fun z => df ratR (PL (qb (k + 1)) u z p)) (stG (qb (k + 1))))) _ (fun i _ => ?_)).trans ?_
  · refine (sl_swap (fun (x : St) (j : Nat) => df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 j (sh (qb (k + 1)) p.1 i x)) p)) (rg 2) (stG (qb (k + 1)))).trans ?_
    refine (sl_ext _ (fun _ => sl (fun z => df ratR (PL (qb (k + 1)) u z p)) (stG (qb (k + 1)))) _ (fun j _ => ?_)).trans (sl_con _ _)
    exact (sum_sh (qb (k + 1)) p.1 i (fun z => df ratR (PL (qb (k + 1)) u (sh (qb (k + 1)) p.2 j z) p))).trans (sum_sh (qb (k + 1)) p.2 j (fun z => df ratR (PL (qb (k + 1)) u z p)))
  · rw [sl_con, show (4 : Nat) = 2 * 2 from rfl, SU2CharExp.cN_mul]
    lib_ring

/-- the action, with the defects 2 (1 − re) -/
def Ac (k : Nat) (u : St → Nat → H4 Q) : Q := sl (fun z => sl (fun p => df ratR (PL (qb k) u z p)) pls) (stG (qb k))

include hu in
theorem ac_ta : Ac k u = ratR.add (TA (qb k) u) (TA (qb k) u) := by
  unfold Ac TA
  rw [← sl_add]
  refine sl_ext _ _ _ (fun z _ => ?_)
  rw [← sl_add]
  exact sl_ext _ _ _ (fun p _ => SheetSum.df_unit ratR _ (PL_un (qb k) u hu z p))

include hu in
/-- **the 16 coarse actions against the fine action** -/
theorem sum16 : ratO.le (so (fun o => Ac k (cg k u o))) (ratR.mul (cN ratR 16) (Ac (k + 1) u)) := by
  refine ratO.le_trans _ _ _ (so_le _ (fun o => sl (fun z => sl (fun p => ratR.mul (cN ratR 4) (R2 k u (En k o z) p)) pls) (stG (qb k))) (fun o =>
    sl_le _ _ _ (fun z hz => sl_le _ _ _ (fun p hp => sec2 k u hu o z (stG_in (qb k) z hz) p hp)))) ?_
  refine R2aAbs.leq ratR ratO _ _ ((so_sum k (fun x => sl (fun p => ratR.mul (cN ratR 4) (R2 k u x p)) pls)).trans ?_)
  refine (sl_swap (fun (x : St) (p : Nat × Nat) => ratR.mul (cN ratR 4) (R2 k u x p)) pls (stG (qb (k + 1)))).trans ?_
  refine (sl_ext _ (fun p => ratR.mul (cN ratR 16) (sl (fun z => df ratR (PL (qb (k + 1)) u z p)) (stG (qb (k + 1))))) _ (fun p _ => ?_)).trans ?_
  · rw [sl_mul, sum_R2, show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul, ratR.mul_assoc]
  · rw [sl_mul]
    exact congrArg _ (sl_swap (fun (z : St) (p : Nat × Nat) => df ratR (PL (qb (k + 1)) u z p)) pls (stG (qb (k + 1)))).symm

end

/-- **a lower bound of the action passes to the doubled box** -/
theorem act_up (k : Nat) (m : Q) (h : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le m (TA (qb k) u))
    (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ratO.le m (TA (qb (k + 1)) u) := by
  have a := so_le (fun _ => ratR.add m m) (fun o => Ac k (cg k u o)) (fun o => by
    rw [ac_ta k _ (cg_un k u hu o)]
    exact ratO.add_le_add _ _ _ _ (h _ (cg_un k u hu o)) (h _ (cg_un k u hu o)))
  rw [so_con] at a
  have b := ratO.le_trans _ _ _ a (sum16 k u hu)
  rw [ac_ta (k + 1) u hu] at b
  have b' := UVRec.to_sub ratR ratO _ _ b
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 2 (Nat.succ_pos 1))
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 16 (Nat.succ_pos 15))
  refine ratO.le_trans _ _ _ b' (R2aAbs.leq ratR ratO _ _ ?_)
  generalize cN ratR 16 = c
  show _ = ratR.mul c (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _)
  lib_ring

/-- **a bound on one box holds on all larger ones** -/
theorem act_all (k : Nat) (m : Q) (h : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le m (TA (qb k) u)) :
    ∀ j, ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le m (TA (qb (k + j)) u)
  | 0 => h
  | j + 1 => act_up (k + j) m (act_all k m h j)

theorem base (j : Nat) : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le (TwistGap.dbl ratR ratR.one) (TA (qb (0 + j)) u) :=
  act_all 0 _ (SymLow.sym_low 0) j

end SymDouble

#print axioms SymDouble.so_sum
#print axioms SymDouble.sign2
#print axioms SymDouble.sec2
#print axioms SymDouble.sum16
#print axioms SymDouble.act_up
#print axioms SymDouble.act_all
#print axioms SymDouble.base
