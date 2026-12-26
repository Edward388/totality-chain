/-
  ym/ActDouble — T45, CL1-b3, step 4b, route 3, step 3-5b1g: a lower bound for the action of the doubly twisted box passes to the box
  with doubled sides.
  A field u of unit quaternions on the box k + 1 gives 16 coarse fields on the box k, one for each offset o in {0,1}^4: the coarse site z
  sits at the fine site with coordinates 2 z or 2 z − 1 (round the circle), the coarse link is the product of two fine links.
    D, En      the coordinates of the coarse sites; d_inc: two fine steps are one coarse step
    d_sum      over both offsets the coarse coordinates meet every fine coordinate exactly once
    sign2      the twist of the coarse plaquette is the product of the signs of its four fine plaquettes, for every offset
    sec2       the defect of the coarse plaquette is at most 4 times the sum of the defects of its four fine plaquettes
    sum16      the sum over the 16 offsets of the coarse actions is at most 16 times the fine action
    act_up     **if the action of every field of unit quaternions on the box k is at least m, the same holds on the box k + 1**
    act_all    the same on all boxes k + j
  The action is written with the defects df = 2 (1 − re).  In words: the least action of the flux does not decrease when the sides are
  doubled.  Status: a statement on the least classical action only.  For the ratio of partition functions it acts against the gain
  asked for in ym/FluxGain.  A strict increase, measured on small boxes in double precision, is not proved here.
  Lean 4 core only, no axioms.
-/
import ym.BoxFlux

namespace ActDouble

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing TwistBox
open TwistGap (H4 qm qc qn)
open SheetSum (df qo)
open RectStokes (qs pa pb pq sg1 sg2 sd1 sd2 lp)
open RpPlaq (sl sl_ext sl_add sl_swap sl_rg SS pls_all sum_inc)
open SU2Char (cN cN_add)
open BoxFlux

/-! ## coordinates -/

/-- the fine coordinate of the coarse coordinate z on a circle of length m + 1, for the offsets 0 and 1 -/
def D (m : Nat) : Nat → Nat → Nat
  | 0, z => z + z
  | _ + 1, 0 => m + m + 1
  | _ + 1, z + 1 => z + z + 1

theorem inc_top (s x : Nat) (h : x + 1 = s) : inc s x = 0 := by
  unfold inc
  exact if_pos h

theorem dbl_lt (a b : Nat) (h : a < b) : a + a + 1 < b + b := by
  have e : a + a + 1 + 1 = (a + 1) + (a + 1) := by lib_nat
  show a + a + 1 + 1 ≤ b + b
  rw [e]
  exact Nat.add_le_add h h

theorem d_inc (m o z : Nat) (hz : z < m + 1) : inc (m + 1 + (m + 1)) (inc (m + 1 + (m + 1)) (D m o z)) = D m o (inc (m + 1) z) := by
  have top : m + m + 1 + 1 = m + 1 + (m + 1) := by lib_nat
  cases o with
  | zero =>
    show inc _ (inc _ (z + z)) = _
    rw [inc_low _ (z + z) (dbl_lt z (m + 1) hz)]
    cases Nat.lt_or_ge (z + 1) (m + 1) with
    | inl h =>
      have e : z + z + 1 + 1 = z + 1 + (z + 1) := by lib_nat
      rw [inc_low (m + 1) z h, inc_low _ (z + z + 1) (by rw [e]; exact Nat.lt_of_le_of_lt (Nat.le_succ _) (dbl_lt (z + 1) (m + 1) h))]
      exact e
    | inr h =>
      have e : z = m := Nat.le_antisymm (Nat.le_of_lt_succ hz) (Nat.le_of_succ_le_succ h)
      rw [e, inc_top (m + 1) m rfl, inc_top _ (m + m + 1) top]
      rfl
  | succ o =>
    cases z with
    | zero =>
      show inc _ (inc _ (m + m + 1)) = _
      rw [inc_top _ (m + m + 1) top, inc_low _ 0 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le (m + m)))) (Nat.le_of_eq top))]
      cases m with
      | zero => rfl
      | succ n =>
        rw [inc_low (n + 1 + 1) 0 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))]
        rfl
    | succ y =>
      show inc _ (inc _ (y + y + 1)) = _
      have e : y + y + 1 + 1 = y + 1 + (y + 1) := by lib_nat
      have l := dbl_lt (y + 1) (m + 1) hz
      rw [inc_low _ (y + y + 1) (by rw [e]; exact Nat.lt_of_le_of_lt (Nat.le_succ _) l), e, inc_low _ (y + 1 + (y + 1)) l]
      cases Nat.lt_or_ge (y + 1 + 1) (m + 1) with
      | inl h =>
        rw [inc_low (m + 1) (y + 1) h]
        rfl
      | inr h =>
        have q : y + 1 = m := Nat.le_antisymm (Nat.le_of_lt_succ hz) (Nat.le_of_succ_le_succ h)
        rw [q, inc_top (m + 1) m rfl]
        rfl

/-- the three possible positions of a pair of neighbours with respect to 0 -/
def T3 (a b c : Bool) : Prop := (a = true ∧ b = false ∧ c = true) ∨ (a = false ∧ b = true ∧ c = true) ∨ (a = false ∧ b = false ∧ c = false)

theorem d_tri (m o z : Nat) (hz : z < m + 1) : T3 (Nat.beq (D m o z) 0) (Nat.beq (inc (m + 1 + (m + 1)) (D m o z)) 0) (Nat.beq z 0) := by
  cases o with
  | zero =>
    show T3 (Nat.beq (z + z) 0) (Nat.beq (inc _ (z + z)) 0) _
    rw [inc_low _ (z + z) (dbl_lt z (m + 1) hz)]
    cases z with
    | zero => exact Or.inl ⟨rfl, rfl, rfl⟩
    | succ y => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  | succ o =>
    cases z with
    | zero =>
      show T3 (Nat.beq (m + m + 1) 0) (Nat.beq (inc _ (m + m + 1)) 0) _
      rw [inc_top _ (m + m + 1) (by lib_nat)]
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | succ y =>
      show T3 (Nat.beq (y + y + 1) 0) (Nat.beq (inc _ (y + y + 1)) 0) _
      have e : y + y + 1 + 1 = y + 1 + (y + 1) := by lib_nat
      rw [inc_low _ (y + y + 1) (by rw [e]; exact Nat.lt_of_le_of_lt (Nat.le_succ _) (dbl_lt (y + 1) (m + 1) hz))]
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem split2 (g : Nat → Q) : ∀ n, ExpProdE.sumR ratR g (n + n) = ratR.add (ExpProdE.sumR ratR (fun z => g (z + z)) n) (ExpProdE.sumR ratR (fun z => g (z + z + 1)) n)
  | 0 => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | n + 1 => by
    have e : n + 1 + (n + 1) = n + n + 1 + 1 := by lib_nat
    rw [e]
    show ratR.add (ratR.add (ExpProdE.sumR ratR g (n + n)) (g (n + n))) (g (n + n + 1)) = ratR.add (ratR.add _ (g (n + n))) (ratR.add _ (g (n + n + 1)))
    rw [split2 g n]
    lib_ring

/-- **over both offsets every fine coordinate is met once** -/
theorem d_sum (m : Nat) (g : Nat → Q) : sl (fun o => sl (fun z => g (D m o z)) (rg (m + 1))) (rg 2) = sl g (rg (m + 1 + (m + 1))) := by
  show ratR.add (sl (fun z => g (D m 1 z)) (rg (m + 1))) (ratR.add (sl (fun z => g (z + z)) (rg (m + 1))) ratR.zero) = _
  rw [sl_rg, sl_rg, sl_rg, split2, ExpProdE.sumR_split ratR (fun z => g (D m 1 z)) m]
  show ratR.add (ratR.add (g (m + m + 1)) (ExpProdE.sumR ratR (fun z => g (z + z + 1)) m)) _ = ratR.add _ (ratR.add (ExpProdE.sumR ratR (fun z => g (z + z + 1)) m) (g (m + m + 1)))
  generalize ExpProdE.sumR ratR (fun z => g (z + z + 1)) m = x
  generalize ExpProdE.sumR ratR (fun z => g (z + z)) (m + 1) = y
  lib_ring

/-! ## sites -/

def pm (k : Nat) : Nat := Nat.pred (2 ^ k)

theorem pw_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.succ_pos 0
  | k + 1 => by
    rw [two_pow]
    exact Nat.lt_of_lt_of_le (pw_pos k) (Nat.le_add_right _ _)

theorem pm_eq (k : Nat) : 2 ^ k = pm k + 1 := by
  unfold pm
  have h := pw_pos k
  generalize 2 ^ k = s at h ⊢
  cases s with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n => rfl

theorem pm_two (k : Nat) : 2 ^ (k + 1) = pm k + 1 + (pm k + 1) := by rw [two_pow, ← pm_eq]

/-- the fine site of the coarse site z for the offset o -/
def En (k : Nat) (o z : St) : St := (D (pm k) o.1 z.1, D (pm k) o.2.1 z.2.1, D (pm k) o.2.2.1 z.2.2.1, D (pm (k + 1)) o.2.2.2 z.2.2.2)

theorem di (k o z : Nat) (hz : z < 2 ^ k) : inc (2 ^ (k + 1)) (inc (2 ^ (k + 1)) (D (pm k) o z)) = D (pm k) o (inc (2 ^ k) z) := by
  have h := d_inc (pm k) o z (by rw [← pm_eq]; exact hz)
  rw [← pm_two, ← pm_eq] at h
  exact h

theorem dt (k o z : Nat) (hz : z < 2 ^ k) : T3 (Nat.beq (D (pm k) o z) 0) (Nat.beq (inc (2 ^ (k + 1)) (D (pm k) o z)) 0) (Nat.beq z 0) := by
  have h := d_tri (pm k) o z (by rw [← pm_eq]; exact hz)
  rw [← pm_two] at h
  exact h

theorem ds (k : Nat) (g : Nat → Q) : sl (fun o => sl (fun z => g (D (pm k) o z)) (rg (2 ^ k))) (rg 2) = sl g (rg (2 ^ (k + 1))) := by
  have h := d_sum (pm k) g
  rw [← pm_two, ← pm_eq] at h
  exact h

/-- **two fine steps are one coarse step** -/
theorem en_up (k : Nat) (o z : St) (hz : InB k z) : ∀ μ, up (k + 1) (up (k + 1) (En k o z) μ) μ = En k o (up k z μ)
  | 0 => congrArg (fun a => ((a, (En k o z).2) : St)) (di k o.1 z.1 hz.1)
  | 1 => congrArg (fun a => (((En k o z).1, a, (En k o z).2.2) : St)) (di k o.2.1 z.2.1 hz.2.1)
  | 2 => congrArg (fun a => (((En k o z).1, (En k o z).2.1, a, (En k o z).2.2.2) : St)) (di k o.2.2.1 z.2.2.1 hz.2.2.1)
  | _ + 3 => congrArg (fun a => (((En k o z).1, (En k o z).2.1, (En k o z).2.2.1, a) : St)) (di (k + 1) o.2.2.2 z.2.2.2 hz.2.2.2)

/-- the sum over the 16 offsets -/
def so (f : St → Q) : Q := sl (fun o1 => sl (fun o2 => sl (fun o3 => sl (fun o4 => f (o1, o2, o3, o4)) (rg 2)) (rg 2)) (rg 2)) (rg 2)

theorem so_le (f g : St → Q) (h : ∀ o, ratO.le (f o) (g o)) : ratO.le (so f) (so g) :=
  sl_le _ _ _ (fun _ _ => sl_le _ _ _ (fun _ _ => sl_le _ _ _ (fun _ _ => sl_le _ _ _ (fun _ _ => h _))))

theorem so_con (c : Q) : so (fun _ => c) = ratR.mul (cN ratR 16) c := by
  unfold so
  rw [sl_con, sl_con, sl_con, sl_con, show (16 : Nat) = 2 * (2 * (2 * 2)) from rfl, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  lib_ring

/-- **the 16 coarse boxes cover the fine box once** -/
theorem so_sum (k : Nat) (g : St → Q) : so (fun o => sl (fun z => g (En k o z)) (sts k)) = sl g (sts (k + 1)) := by
  rw [nest (k + 1) g]
  unfold so
  -- the last coordinate
  have l4 : ∀ G : Nat → Nat → Nat → Nat → Q,
      sl (fun o => sl (fun a => sl (fun b => sl (fun c => sl (fun d => G a b c (D (pm (k + 1)) o d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) (rg 2)
        = sl (fun a => sl (fun b => sl (fun c => sl (fun d => G a b c d) (rg (2 ^ (k + 1 + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k)) := fun G =>
    (sl_swap _ _ _).trans (sl_ext _ _ _ (fun a _ => (sl_swap _ _ _).trans (sl_ext _ _ _ (fun b _ => (sl_swap _ _ _).trans (sl_ext _ _ _ (fun c _ => ds (k + 1) (G a b c)))))))
  have l3 : ∀ G : Nat → Nat → Nat → Q,
      sl (fun o => sl (fun a => sl (fun b => sl (fun c => G a b (D (pm k) o c)) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) (rg 2)
        = sl (fun a => sl (fun b => sl (fun c => G a b c) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k)) := fun G =>
    (sl_swap _ _ _).trans (sl_ext _ _ _ (fun a _ => (sl_swap _ _ _).trans (sl_ext _ _ _ (fun b _ => ds k (G a b)))))
  have l2 : ∀ G : Nat → Nat → Q,
      sl (fun o => sl (fun a => sl (fun b => G a (D (pm k) o b)) (rg (2 ^ k))) (rg (2 ^ k))) (rg 2)
        = sl (fun a => sl (fun b => G a b) (rg (2 ^ (k + 1)))) (rg (2 ^ k)) := fun G =>
    (sl_swap _ _ _).trans (sl_ext _ _ _ (fun a _ => ds k (G a)))
  refine Eq.trans (sl_ext _ (fun o1 => sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (D (pm k) o1 a, b, c, d)) (rg (2 ^ (k + 1 + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) _ (fun o1 _ => ?_)) ?_
  · refine Eq.trans (sl_ext _ (fun o2 => sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (D (pm k) o1 a, D (pm k) o2 b, c, d)) (rg (2 ^ (k + 1 + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) _ (fun o2 _ => ?_)) ?_
    · refine Eq.trans (sl_ext _ (fun o3 => sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (D (pm k) o1 a, D (pm k) o2 b, D (pm k) o3 c, d)) (rg (2 ^ (k + 1 + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))) _ (fun o3 _ => ?_)) ?_
      · refine Eq.trans (sl_ext _ _ _ (fun o4 _ => nest k _)) ?_
        exact l4 (fun a b c d => g (D (pm k) o1 a, D (pm k) o2 b, D (pm k) o3 c, d))
      · exact l3 (fun a b c => sl (fun d => g (D (pm k) o1 a, D (pm k) o2 b, c, d)) (rg (2 ^ (k + 1 + 1))))
    · exact l2 (fun a b => sl (fun c => sl (fun d => g (D (pm k) o1 a, b, c, d)) (rg (2 ^ (k + 1 + 1)))) (rg (2 ^ (k + 1))))
  · exact ds k (fun a => sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1 + 1)))) (rg (2 ^ (k + 1)))) (rg (2 ^ (k + 1))))

/-! ## signs -/

def xr (a b : Bool) : Bool := cond a (!b) b

theorem sm (a b : Bool) : ratR.mul (BoxFlux.sgn a) (BoxFlux.sgn b) = BoxFlux.sgn (xr a b) := by
  cases a <;> cases b
  · show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  · show ratR.mul ratR.one (ratR.neg ratR.one) = ratR.neg ratR.one
    lib_ring
  · show ratR.mul (ratR.neg ratR.one) ratR.one = ratR.neg ratR.one
    lib_ring
  · show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one
    lib_ring

theorem four (p q r s : Bool) : ratR.mul (ratR.mul ratR.one (ratR.mul (ratR.mul ratR.one (BoxFlux.sgn p)) (BoxFlux.sgn q))) (ratR.mul (ratR.mul ratR.one (BoxFlux.sgn r)) (BoxFlux.sgn s)) = BoxFlux.sgn (xr (xr p q) (xr r s)) := by
  rw [ratR.one_mul (BoxFlux.sgn p), ratR.one_mul (BoxFlux.sgn r), sm, sm, ratR.one_mul, sm]

theorem xsq (t a0 a1 a b0 b1 b : Bool) (ha : T3 a0 a1 a) (hb : T3 b0 b1 b) :
    xr (xr (t && (a0 && b0)) (t && (a0 && b1))) (xr (t && (a1 && b0)) (t && (a1 && b1))) = (t && (a && b)) := by
  cases ha with
  | inl h => cases h.1; cases h.2.1; cases h.2.2; cases hb with
    | inl h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
    | inr hb => cases hb with
      | inl h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
      | inr h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
  | inr ha => cases ha with
    | inl h => cases h.1; cases h.2.1; cases h.2.2; cases hb with
      | inl h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
      | inr hb => cases hb with
        | inl h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
        | inr h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
    | inr h => cases h.1; cases h.2.1; cases h.2.2; cases hb with
      | inl h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
      | inr hb => cases hb with
        | inl h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl
        | inr h => cases h.1; cases h.2.1; cases h.2.2; cases t <;> rfl

/-- **the coarse sign is the product of the four fine signs** -/
theorem sign2 (k : Nat) (o z : St) (hz : InB k z) : ∀ p, p ∈ pls →
    pr (fun i => pr (fun j => sg FF (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p) 2) 2 = sg FF z p := by
  have E : ∀ (p : Nat × Nat) (S T a b : Nat) (za zb : Bool), T3 (Nat.beq a 0) (Nat.beq (inc S a) 0) (Nat.beq (co z p.1) 0) → T3 (Nat.beq b 0) (Nat.beq (inc T b) 0) (Nat.beq (co z p.2) 0) →
      (∀ i j, co (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p.1 = itr S i a) →
      (∀ i j, co (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p.2 = itr T j b) →
      pr (fun i => pr (fun j => sg FF (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p) 2) 2 = sg FF z p := fun p S T a b _ _ ha hb h1 h2 => by
    refine Eq.trans (pr_ext _ _ 2 (fun i _ => pr_ext _ (fun j => BoxFlux.sgn (inF p FF && (Nat.beq (itr S i a) 0 && Nat.beq (itr T j b) 0))) 2 (fun j _ => ?_))) ?_
    · show BoxFlux.sgn (inF p FF && (Nat.beq (co (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p.1) 0 && Nat.beq (co (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p.2) 0)) = _
      rw [h1, h2]
    · exact (four _ _ _ _).trans (congrArg BoxFlux.sgn (xsq (inF p FF) _ _ _ _ _ _ ha hb))
  have t0 := dt k o.1 z.1 hz.1
  have t1 := dt k o.2.1 z.2.1 hz.2.1
  have t2 := dt k o.2.2.1 z.2.2.1 hz.2.2.1
  have t3 := dt (k + 1) o.2.2.2 z.2.2.2 hz.2.2.2
  exact pls_all (fun p => pr (fun i => pr (fun j => sg FF (sh (k + 1) p.2 j (sh (k + 1) p.1 i (En k o z))) p) 2) 2 = sg FF z p)
    (E (0, 1) _ _ _ _ true true t0 t1 (fun i j => by show co (sh (k + 1) 1 j (sh (k + 1) 0 i (En k o z))) 0 = _; rw [BoxFlux.sh1, BoxFlux.sh0]; rfl) (fun i j => by show co (sh (k + 1) 1 j (sh (k + 1) 0 i (En k o z))) 1 = _; rw [BoxFlux.sh1, BoxFlux.sh0]; rfl))
    (E (0, 2) _ _ _ _ true true t0 t2 (fun i j => by show co (sh (k + 1) 2 j (sh (k + 1) 0 i (En k o z))) 0 = _; rw [BoxFlux.sh2, BoxFlux.sh0]; rfl) (fun i j => by show co (sh (k + 1) 2 j (sh (k + 1) 0 i (En k o z))) 2 = _; rw [BoxFlux.sh2, BoxFlux.sh0]; rfl))
    (E (0, 3) _ _ _ _ true true t0 t3 (fun i j => by show co (sh (k + 1) 3 j (sh (k + 1) 0 i (En k o z))) 0 = _; rw [BoxFlux.sh3, BoxFlux.sh0]; rfl) (fun i j => by show co (sh (k + 1) 3 j (sh (k + 1) 0 i (En k o z))) 3 = _; rw [BoxFlux.sh3, BoxFlux.sh0]; rfl))
    (E (1, 2) _ _ _ _ true true t1 t2 (fun i j => by show co (sh (k + 1) 2 j (sh (k + 1) 1 i (En k o z))) 1 = _; rw [BoxFlux.sh2, BoxFlux.sh1]; rfl) (fun i j => by show co (sh (k + 1) 2 j (sh (k + 1) 1 i (En k o z))) 2 = _; rw [BoxFlux.sh2, BoxFlux.sh1]; rfl))
    (E (1, 3) _ _ _ _ true true t1 t3 (fun i j => by show co (sh (k + 1) 3 j (sh (k + 1) 1 i (En k o z))) 1 = _; rw [BoxFlux.sh3, BoxFlux.sh1]; rfl) (fun i j => by show co (sh (k + 1) 3 j (sh (k + 1) 1 i (En k o z))) 3 = _; rw [BoxFlux.sh3, BoxFlux.sh1]; rfl))
    (E (2, 3) _ _ _ _ true true t2 t3 (fun i j => by show co (sh (k + 1) 3 j (sh (k + 1) 2 i (En k o z))) 2 = _; rw [BoxFlux.sh3, BoxFlux.sh2]; rfl) (fun i j => by show co (sh (k + 1) 3 j (sh (k + 1) 2 i (En k o z))) 3 = _; rw [BoxFlux.sh3, BoxFlux.sh2]; rfl))

/-! ## the coarse field -/

section
variable (k : Nat) (u : St → Nat → H4 Q)

/-- the coarse field -/
def cg (o z : St) (μ : Nat) : H4 Q := qm ratR (u (En k o z) μ) (u (up (k + 1) (En k o z) μ) μ)

/-- the action of the four fine plaquettes on a coarse one -/
def R2 (x : St) (p : Nat × Nat) : Q := sl (fun i => sl (fun j => df ratR (PL (k + 1) u (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p)) (rg 2)) (rg 2)

variable (hu : ∀ z μ, qn ratR (u z μ) = ratR.one)

include hu in
theorem cg_un (o z : St) (μ : Nat) : qn ratR (cg k u o z μ) = ratR.one := RectStokes.un_mul ratR _ _ (hu _ _) (hu _ _)

include hu in
/-- **the coarse plaquette against its four fine ones** -/
theorem sec2 (o z : St) (hz : InB k z) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (df ratR (PL k (cg k u o) z p)) (ratR.mul (cN ratR 4) (R2 k u (En k o z) p)) := by
  let x := En k o z
  let a : Nat → Nat → H4 Q := fun i j => u (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p.1
  let b : Nat → Nat → H4 Q := fun i j => u (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p.2
  let s : Nat → Nat → Q := fun i j => sg FF (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p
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
  have q : ∀ i j, pq ratR a b s i j = PL (k + 1) u (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p := fun i j => by
    show qs ratR _ (qm ratR (qm ratR (qm ratR _ (u (sh (k + 1) p.2 j (up (k + 1) (sh (k + 1) p.1 i x) p.1)) p.2)) _) _) = _
    rw [sh_up (k + 1) p.1 p.2 (up_comm (k + 1) p hp)]
    rfl
  have e2 : sd2 ratR a b s 2 2 = R2 k u x p := by
    show ratR.add (ratR.add (ratR.add ratR.zero (df ratR (pq ratR a b s 1 0))) (df ratR (pq ratR a b s 1 1))) (ratR.add (ratR.add (ratR.add ratR.zero (df ratR (pq ratR a b s 0 0))) (df ratR (pq ratR a b s 0 1))) ratR.zero) = _
    rw [q, q, q, q]
    show _ = ratR.add (ratR.add (df ratR (PL (k + 1) u (sh (k + 1) p.2 1 (sh (k + 1) p.1 1 x)) p)) (ratR.add (df ratR (PL (k + 1) u (sh (k + 1) p.2 0 (sh (k + 1) p.1 1 x)) p)) ratR.zero))
      (ratR.add (ratR.add (df ratR (PL (k + 1) u (sh (k + 1) p.2 1 (sh (k + 1) p.1 0 x)) p)) (ratR.add (df ratR (PL (k + 1) u (sh (k + 1) p.2 0 (sh (k + 1) p.1 0 x)) p)) ratR.zero)) ratR.zero)
    generalize df ratR (PL (k + 1) u (sh (k + 1) p.2 1 (sh (k + 1) p.1 1 x)) p) = d11
    generalize df ratR (PL (k + 1) u (sh (k + 1) p.2 0 (sh (k + 1) p.1 1 x)) p) = d10
    generalize df ratR (PL (k + 1) u (sh (k + 1) p.2 1 (sh (k + 1) p.1 0 x)) p) = d01
    generalize df ratR (PL (k + 1) u (sh (k + 1) p.2 0 (sh (k + 1) p.1 0 x)) p) = d00
    lib_ring
  have m1 : sh (k + 1) p.1 2 x = En k o (up k z p.1) := en_up k o z hz p.1
  have m2 : sh (k + 1) p.2 2 x = En k o (up k z p.2) := en_up k o z hz p.2
  have e3 : lp ratR a b 2 2 = qm ratR (qm ratR (qm ratR (cg k u o z p.1) (cg k u o (up k z p.1) p.2)) (qc ratR (cg k u o (up k z p.2) p.1))) (qc ratR (cg k u o z p.2)) := by
    have h1 : pa ratR a 0 2 = cg k u o z p.1 := by
      show qm ratR (qm ratR (qo ratR) (u x p.1)) (u (up (k + 1) x p.1) p.1) = _
      rw [RectStokes.one_qm]
      rfl
    have h2 : pb ratR b 2 2 = cg k u o (up k z p.1) p.2 := by
      show qm ratR (qm ratR (qo ratR) (u (sh (k + 1) p.1 2 x) p.2)) (u (up (k + 1) (sh (k + 1) p.1 2 x) p.2) p.2) = _
      rw [RectStokes.one_qm, m1]
      rfl
    have h3 : pa ratR a 2 2 = cg k u o (up k z p.2) p.1 := by
      show qm ratR (qm ratR (qo ratR) (u (sh (k + 1) p.2 2 x) p.1)) (u (sh (k + 1) p.2 2 (up (k + 1) x p.1)) p.1) = _
      rw [RectStokes.one_qm, sh_up (k + 1) p.1 p.2 (up_comm (k + 1) p hp), m2]
      rfl
    have h4 : pb ratR b 0 2 = cg k u o z p.2 := by
      show qm ratR (qm ratR (qo ratR) (u x p.2)) (u (up (k + 1) x p.2) p.2) = _
      rw [RectStokes.one_qm]
      rfl
    unfold lp
    rw [h1, h2, h3, h4]
  rw [e1, e2, e3] at r
  exact r

/-- the sum of the fine sections over the fine box -/
theorem sum_R2 (p : Nat × Nat) : sl (fun x => R2 k u x p) (sts (k + 1)) = ratR.mul (cN ratR 4) (sl (fun z => df ratR (PL (k + 1) u z p)) (sts (k + 1))) := by
  unfold R2
  refine (sl_swap (fun (x : St) (i : Nat) => sl (fun j => df ratR (PL (k + 1) u (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p)) (rg 2)) (rg 2) (sts (k + 1))).trans ?_
  refine (sl_ext _ (fun _ => ratR.mul (cN ratR 2) (sl (fun z => df ratR (PL (k + 1) u z p)) (sts (k + 1)))) _ (fun i _ => ?_)).trans ?_
  · refine (sl_swap (fun (x : St) (j : Nat) => df ratR (PL (k + 1) u (sh (k + 1) p.2 j (sh (k + 1) p.1 i x)) p)) (rg 2) (sts (k + 1))).trans ?_
    refine (sl_ext _ (fun _ => sl (fun z => df ratR (PL (k + 1) u z p)) (sts (k + 1))) _ (fun j _ => ?_)).trans (sl_con _ _)
    exact (sum_sh (k + 1) p.1 i (fun z => df ratR (PL (k + 1) u (sh (k + 1) p.2 j z) p))).trans (sum_sh (k + 1) p.2 j (fun z => df ratR (PL (k + 1) u z p)))
  · rw [sl_con, show (4 : Nat) = 2 * 2 from rfl, SU2CharExp.cN_mul]
    lib_ring

/-- the action, with the defects 2 (1 − re) -/
def Ac (k : Nat) (u : St → Nat → H4 Q) : Q := SS k (fun z p => df ratR (PL k u z p))

include hu in
/-- **the 16 coarse actions against the fine action** -/
theorem sum16 : ratO.le (so (fun o => Ac k (cg k u o))) (ratR.mul (cN ratR 16) (Ac (k + 1) u)) := by
  refine ratO.le_trans _ _ _ (so_le _ (fun o => sl (fun z => sl (fun p => ratR.mul (cN ratR 4) (R2 k u (En k o z) p)) pls) (sts k)) (fun o =>
    sl_le _ _ _ (fun z hz => sl_le _ _ _ (fun p hp => sec2 k u hu o z (sts_in k z hz) p hp)))) ?_
  refine R2aAbs.leq ratR ratO _ _ ((so_sum k (fun x => sl (fun p => ratR.mul (cN ratR 4) (R2 k u x p)) pls)).trans ?_)
  refine (sl_swap (fun (x : St) (p : Nat × Nat) => ratR.mul (cN ratR 4) (R2 k u x p)) pls (sts (k + 1))).trans ?_
  refine (sl_ext _ (fun p => ratR.mul (cN ratR 16) (sl (fun z => df ratR (PL (k + 1) u z p)) (sts (k + 1)))) _ (fun p _ => ?_)).trans ?_
  · rw [sl_mul, sum_R2, show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul, ratR.mul_assoc]
  · rw [sl_mul]
    exact congrArg _ (sl_swap (fun (z : St) (p : Nat × Nat) => df ratR (PL (k + 1) u z p)) pls (sts (k + 1))).symm

end

/-- **a lower bound of the action passes to the doubled box** -/
theorem act_up (k : Nat) (m : Q) (h : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le m (Ac k u))
    (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ratO.le m (Ac (k + 1) u) := by
  have a := so_le (fun _ => m) _ (fun o => h (cg k u o) (cg_un k u hu o))
  rw [so_con] at a
  have b := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ a (sum16 k u hu))
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 16 (Nat.succ_pos 15))
  refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
  generalize cN ratR 16 = c
  lib_ring

theorem act_all (k : Nat) (m : Q) (h : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le m (Ac k u)) :
    ∀ j, ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ratO.le m (Ac (k + j) u)
  | 0 => h
  | j + 1 => act_up (k + j) m (act_all k m h j)

end ActDouble

#print axioms ActDouble.d_sum
#print axioms ActDouble.so_sum
#print axioms ActDouble.sign2
#print axioms ActDouble.sec2
#print axioms ActDouble.sum16
#print axioms ActDouble.act_up
#print axioms ActDouble.act_all
