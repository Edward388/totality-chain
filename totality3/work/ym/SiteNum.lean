/-
  ym/SiteNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15dt): **the sites of the box of ym/BoxAt and of the box of ym/GBox**.
  The box of the partition function (ym/GBox) has sites with four natural coordinates, the box of ym/BoxAt points in products of Pt j.  Here a point of a ring gets its number.
    pn, np       the number of a point of Pt j and the point of a number, inverse to each other
    pn_ns        **the next point of the ring has the next number on the circle**
    ps_rg        a sum over the points is the sum over the numbers
    st, st_nx    the site of a point of the box; the neighbours agree in all four directions
    st_ss        a sum over the box is the sum over the sites
    act          **the action of ym/BoxTurn is 2 (number of plaquettes) − 2 Σ re of ym/GBox, so β Ad + 2 Act = 2 β nP**
  The links are numbered in the next step; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxLow
import ym.GSeq
import ym.BasePlain

namespace SiteNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain QBinom TwistGap SheetSum
open GaussSum (sm)
open HalfOb (Pt)
open RingForm (p0 p1)
open RingShift (el)
open BoxAt (nB ns)
open BoxPlq (lp lx lb PL D6 q1 sm_ap sm_mp sm_ex sm_lx sm_PL)
open BoxTurn (Ad df1)
open BoxLow (nP)
open LatKer (ss ss_app ss_ext re4)
open TwistBox (St inc rg pls)
open GBox (nx InS stG ss_st Act pt pl)
open SU2Char (cN)

/-! ## one ring -/

theorem two (j : Nat) : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
  show 2 ^ j * 2 = _
  lib_nat
theorem two_p : ∀ j, 0 < 2 ^ j
  | 0 => Nat.lt_succ_self 0
  | j + 1 => by
    rw [two j]
    exact Nat.lt_of_lt_of_le (two_p j) (Nat.le_add_right _ _)

/-- the number of a point -/
def pn : (j : Nat) → Pt j → Nat
  | 0, _ => 0
  | j + 1, Sum.inl x => pn j x
  | j + 1, Sum.inr x => 2 ^ j + pn j x

theorem pn_lt : ∀ j x, pn j x < 2 ^ j
  | 0, _ => Nat.lt_succ_self 0
  | j + 1, Sum.inl x => by
    rw [two j]
    exact Nat.lt_of_lt_of_le (pn_lt j x) (Nat.le_add_right _ _)
  | j + 1, Sum.inr x => by
    rw [two j]
    exact Nat.add_lt_add_left (pn_lt j x) _

theorem pn_0 : ∀ j, pn j (p0 j) = 0
  | 0 => rfl
  | j + 1 => pn_0 j

/-- the successor in numbers -/
theorem pn_sc : ∀ j x, (RingShift.sc j x = none ∧ pn j x + 1 = 2 ^ j) ∨ ∃ y, RingShift.sc j x = some y ∧ pn j y = pn j x + 1
  | 0, _ => Or.inl ⟨rfl, rfl⟩
  | j + 1, Sum.inl x => by
    cases pn_sc j x with
    | inl h =>
      refine Or.inr ⟨Sum.inr (p0 j), ?_, ?_⟩
      · show el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (RingShift.sc j x) = _
        rw [h.1]
        rfl
      · show 2 ^ j + pn j (p0 j) = pn j x + 1
        rw [pn_0 j, h.2]
        rfl
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      refine Or.inr ⟨Sum.inl y, ?_, h2⟩
      show el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (RingShift.sc j x) = _
      rw [h1]
      rfl
  | j + 1, Sum.inr x => by
    cases pn_sc j x with
    | inl h =>
      refine Or.inl ⟨?_, ?_⟩
      · show el none (fun y => some (Sum.inr y)) (RingShift.sc j x) = _
        rw [h.1]
        rfl
      · show 2 ^ j + (pn j x + 1) = _
        rw [h.2, two j]
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      refine Or.inr ⟨Sum.inr y, ?_, ?_⟩
      · show el none (fun y => some (Sum.inr y)) (RingShift.sc j x) = _
        rw [h1]
        rfl
      · show 2 ^ j + pn j y = 2 ^ j + (pn j x + 1)
        rw [h2]

/-- **the next point has the next number** -/
theorem pn_ns (j : Nat) (x : Pt j) : pn j (ns j x) = inc (2 ^ j) (pn j x) := by
  unfold BoxAt.ns TwistBox.inc
  cases pn_sc j x with
  | inl h =>
    rw [h.1, if_pos h.2]
    exact pn_0 j
  | inr h =>
    obtain ⟨y, h1, h2⟩ := h
    rw [h1, if_neg (fun e => by
      have a := pn_lt j y
      rw [h2, e] at a
      exact Nat.lt_irrefl _ a)]
    exact h2

theorem ss_rg (f : Nat → Q) (a : Nat) : ∀ b, ss f (rg (a + b)) = ratR.add (ss f (rg a)) (ss (fun k => f (a + k)) (rg b))
  | 0 => by
    show ss f (rg a) = ratR.add (ss f (rg a)) ratR.zero
    generalize ss f (rg a) = x
    lib_ring
  | b + 1 => by
    show ratR.add (f (a + b)) (ss f (rg (a + b))) = ratR.add (ss f (rg a)) (ratR.add (f (a + b)) (ss (fun k => f (a + k)) (rg b)))
    rw [ss_rg f a b]
    generalize f (a + b) = x
    lib_ring

/-- **a sum over the points of the ring** -/
theorem ps_rg : ∀ (j : Nat) (f : Nat → Q), sm ratR (fun x => f (pn j x)) (lp j) = ss f (rg (2 ^ j))
  | 0, _ => rfl
  | j + 1, f => by
    have e0 := sm_ap (Z := Sum (Pt j) (Pt j)) (fun x => f (pn (j + 1) x)) ((lp j).map Sum.inl) ((lp j).map Sum.inr)
    rw [sm_mp (Z := Sum (Pt j) (Pt j)) Sum.inl (fun x => f (pn (j + 1) x)) (lp j), sm_mp (Z := Sum (Pt j) (Pt j)) Sum.inr (fun x => f (pn (j + 1) x)) (lp j)] at e0
    refine Eq.trans e0 ?_
    rw [two j, ss_rg]
    exact congr (congrArg ratR.add (ps_rg j f)) (ps_rg j (fun k => f (2 ^ j + k)))

/-- the point of a number -/
def np : (j : Nat) → Nat → Pt j
  | 0, _ => ()
  | j + 1, k => if k < 2 ^ j then Sum.inl (np j k) else Sum.inr (np j (k - 2 ^ j))

theorem np_pn : ∀ j x, np j (pn j x) = x
  | 0, _ => rfl
  | j + 1, Sum.inl x => by
    show (if pn j x < 2 ^ j then Sum.inl (np j (pn j x)) else Sum.inr (np j (pn j x - 2 ^ j))) = _
    rw [if_pos (pn_lt j x), np_pn j x]
  | j + 1, Sum.inr x => by
    show (if 2 ^ j + pn j x < 2 ^ j then Sum.inl (np j (2 ^ j + pn j x)) else Sum.inr (np j (2 ^ j + pn j x - 2 ^ j))) = _
    rw [if_neg (fun h => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)), LibNatSub.add_sub_l, np_pn j x]

theorem np_l (j k : Nat) (h : k < 2 ^ j) : np (j + 1) k = Sum.inl (np j k) := if_pos h
theorem np_r (j k : Nat) (h : ¬ k < 2 ^ j) : np (j + 1) k = Sum.inr (np j (k - 2 ^ j)) := if_neg h

theorem pn_np : ∀ j k, k < 2 ^ j → pn j (np j k) = k
  | 0, k, h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le k)).symm
  | j + 1, k, h => by
    cases Nat.lt_or_ge k (2 ^ j) with
    | inl l =>
      exact (congrArg (pn (j + 1)) (np_l j k l)).trans (pn_np j k l)
    | inr l =>
      refine (congrArg (pn (j + 1)) (np_r j k (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h l)))).trans ?_
      obtain ⟨m, hm⟩ := BasePlain.le_ex _ _ l
      subst hm
      rw [LibNatSub.add_sub_l]
      show 2 ^ j + pn j (np j m) = _
      rw [pn_np j m (by
        rw [two j] at h
        cases Nat.lt_or_ge m (2 ^ j) with
        | inl g => exact g
        | inr g => exact absurd (Nat.lt_of_lt_of_le h (Nat.add_le_add_left g _)) (Nat.lt_irrefl _))]

/-! ## the box -/

/-- the sides -/
def dm (i j : Nat) : St := (2 ^ i, 2 ^ j, 2 ^ j, 2 ^ j)
/-- the site of a point -/
def st (i j : Nat) (z : Pt i × (Pt j × (Pt j × Pt j))) : St := (pn i z.1, pn j z.2.1, pn j z.2.2.1, pn j z.2.2.2)

theorem st_in (i j : Nat) (z : Pt i × (Pt j × (Pt j × Pt j))) : InS (dm i j) (st i j z) := ⟨pn_lt i _, pn_lt j _, pn_lt j _, pn_lt j _⟩

/-- **the neighbours** -/
theorem st_nx (i j : Nat) (z : Pt i × (Pt j × (Pt j × Pt j))) : ∀ d, d < 4 → st i j (nB i j d z) = nx (dm i j) (st i j z) d
  | 0, _ => congrArg (fun a => (a, (st i j z).2)) (pn_ns i z.1)
  | 1, _ => congrArg (fun a => (pn i z.1, a, pn j z.2.2.1, pn j z.2.2.2)) (pn_ns j z.2.1)
  | 2, _ => congrArg (fun a => (pn i z.1, pn j z.2.1, a, pn j z.2.2.2)) (pn_ns j z.2.2.1)
  | 3, _ => congrArg (fun a => (pn i z.1, pn j z.2.1, pn j z.2.2.1, a)) (pn_ns j z.2.2.2)
  | d + 4, h => absurd (Nat.lt_of_lt_of_le h (Nat.le_add_left 4 d)) (Nat.lt_irrefl _)

/-- **a sum over the box** -/
theorem st_ss (i j : Nat) (f : St → Q) : sm ratR (fun z => f (st i j z)) (lb i j) = ss f (stG (dm i j)) := by
  rw [ss_st]
  unfold BoxPlq.lb
  rw [sm_lx]
  show _ = ss (fun a => ss (fun b => ss (fun c => ss (fun d => f (a, b, c, d)) (rg (2 ^ j))) (rg (2 ^ j))) (rg (2 ^ j))) (rg (2 ^ i))
  rw [← ps_rg i]
  refine sm_ex _ _ (fun x => ?_) _
  rw [sm_lx, ← ps_rg j]
  refine sm_ex _ _ (fun y => ?_) _
  rw [sm_lx, ← ps_rg j]
  refine sm_ex _ _ (fun u => ?_) _
  rw [← ps_rg j]
  rfl

/-! ## the action -/

/-- the links of the box from links at the sites -/
def pull (i j : Nat) (u : St → Nat → H4 Q) (l : Nat × (Pt i × (Pt j × (Pt j × Pt j)))) : H4 Q := u (st i j l.2) l.1

theorem sum1 {A : Type} (β : Q) (g : A → Q) : ∀ l : List A,
    ratR.add (ratR.mul β (sm ratR (fun a => ratR.add (ratR.add ratR.one (ratR.neg (g a))) (ratR.add ratR.one (ratR.neg (g a)))) l)) (ratR.add (ratR.mul β (sm ratR g l)) (ratR.mul β (sm ratR g l))) = ratR.mul β (ratR.add (cN ratR l.length) (cN ratR l.length))
  | [] => by
    show ratR.add (ratR.mul β ratR.zero) (ratR.add (ratR.mul β ratR.zero) (ratR.mul β ratR.zero)) = ratR.mul β (ratR.add ratR.zero ratR.zero)
    lib_ring
  | a :: l => by
    have h := sum1 β g l
    show ratR.add (ratR.mul β (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (g a))) (ratR.add ratR.one (ratR.neg (g a)))) (sm ratR (fun a => ratR.add (ratR.add ratR.one (ratR.neg (g a))) (ratR.add ratR.one (ratR.neg (g a)))) l)))
      (ratR.add (ratR.mul β (ratR.add (g a) (sm ratR g l))) (ratR.mul β (ratR.add (g a) (sm ratR g l)))) = ratR.mul β (ratR.add (cN ratR (l.length + 1)) (cN ratR (l.length + 1)))
    rw [SU2Char.cN_add]
    show _ = ratR.mul β (ratR.add (ratR.add (cN ratR l.length) (ratR.add ratR.zero ratR.one)) (ratR.add (cN ratR l.length) (ratR.add ratR.zero ratR.one)))
    generalize sm ratR (fun a => ratR.add (ratR.add ratR.one (ratR.neg (g a))) (ratR.add ratR.one (ratR.neg (g a)))) l = x at h ⊢
    generalize sm ratR g l = y at h ⊢
    generalize cN ratR l.length = n at h ⊢
    generalize g a = z
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul β x) (ratR.add (ratR.mul β y) (ratR.mul β y))) (ratR.mul β (ratR.add ratR.one ratR.one))) (by lib_ring) ?_
    rw [h]
    lib_ring

theorem ss_sm {A : Type} (f : A → Q) : ∀ l : List A, ss f l = sm ratR f l
  | [] => rfl
  | a :: l => congrArg (ratR.add (f a)) (ss_sm f l)

theorem sm_bt {A : Type} (β : Q) (f : A → Q) : ∀ l : List A, sm ratR (fun a => ratR.mul β (f a)) l = ratR.mul β (sm ratR f l)
  | [] => by
    show ratR.zero = ratR.mul β ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (ratR.mul β (f a)) (sm ratR (fun a => ratR.mul β (f a)) l) = ratR.mul β (ratR.add (f a) (sm ratR f l))
    rw [sm_bt β f l]
    lib_ring

/-- the sum of the plaquettes -/
theorem act_s (i j : Nat) (u : St → Nat → H4 Q) (β : Q) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, σ z p = ratR.one) :
    Act (dm i j) σ β u = ratR.mul β (sm ratR (fun q => (CurlMove.plq ratR (pull i j u) q).w) (PL (nB i j) (lb i j) D6)) := by
  rw [sm_PL, ← sm_bt]
  unfold GBox.Act
  rw [GBox.ss_comm, ss_sm]
  show sm ratR _ D6 = _
  refine BoxTurn.sm_cm _ _ _ (fun p hp => ?_)
  obtain ⟨p1, p2⟩ := BoxTurn.d6 p hp
  rw [← st_ss i j, ← sm_bt]
  refine sm_ex _ _ (fun z => ?_) _
  show ratR.mul (ratR.mul β (σ (st i j z) p)) (re4 (u (st i j z) p.1) (u (nx (dm i j) (st i j z) p.1) p.2) (u (nx (dm i j) (st i j z) p.2) p.1) (u (st i j z) p.2)) = _
  rw [hσ, ← st_nx i j z p.1 p1, ← st_nx i j z p.2 p2]
  show ratR.mul (ratR.mul β ratR.one) _ = ratR.mul β _
  refine congrArg (fun a => ratR.mul a _) ?_
  lib_ring

/-- **the two actions** -/
theorem act (i j : Nat) (u : St → Nat → H4 Q) (β : Q) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, σ z p = ratR.one) :
    ratR.add (ratR.mul β (Ad i j (pull i j u))) (ratR.add (Act (dm i j) σ β u) (Act (dm i j) σ β u)) = ratR.mul β (ratR.add (nP i j) (nP i j)) := by
  rw [act_s i j u β σ hσ]
  exact sum1 β (fun q => (CurlMove.plq ratR (pull i j u) q).w) (PL (nB i j) (lb i j) D6)

end SiteNum
#print axioms SiteNum.two
#print axioms SiteNum.two_p
#print axioms SiteNum.pn_lt
#print axioms SiteNum.pn_0
#print axioms SiteNum.pn_sc
#print axioms SiteNum.pn_ns
#print axioms SiteNum.ss_rg
#print axioms SiteNum.ps_rg
#print axioms SiteNum.np_pn
#print axioms SiteNum.pn_np
#print axioms SiteNum.st_in
#print axioms SiteNum.st_nx
#print axioms SiteNum.st_ss
#print axioms SiteNum.sum1
#print axioms SiteNum.ss_sm
#print axioms SiteNum.sm_bt
#print axioms SiteNum.act_s
#print axioms SiteNum.act
#print axioms SiteNum.np_l
#print axioms SiteNum.np_r
