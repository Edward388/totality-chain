/-
  ym/ClosedCyc — T45, CL1-b3, step 4b, route 3, step 3-5b1f: one finite condition on one box bounds the flux ratio in all larger boxes.
  Start g r: for the box with the sides 4 (r_i + 1), at the coupling β = 2 g, the four losses are at most 101/100 and the four flux ratios at least 99/100.
    cyc        **Start for a box gives Start for the box with all four sides doubled** (four times ClosedStep.step3, with rational constants)
    all_box    so Start holds after every number of doublings
    rat_all    **ratS (k + j) β ≥ 99/100 for all j**, in the limit of the order of truncation, if Start holds for the box of side 2^k, k ≥ 2
    StartCell  the open statement: at every coupling some box satisfies Start;  start_use: what it gives
  ratS is the ratio behind the coupling t_k (ym/TwistRat).  Start for a first box is a hypothesis; that some box satisfies it is not proved here.
  The constants are printed by tools/closedcyc.py.  Lean 4 core only, no axioms.
-/
import ym.ClosedStep
import ym.TwistRat

namespace ClosedCyc

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI LatKer BoxKer StepAct TrBox TrFlux LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep
open TwistBox (St TZ)
open YMChain (Pos)

/-! ## a decision procedure for closed inequalities between fractions -/

inductive Ex
  | l (n : Nat)
  | o
  | z
  | add (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)

theorem dpos : 0 < 10000 := Nat.succ_pos 9999

/-- n / 10000 -/
def l (n : Nat) : Q := normQ (Int.ofNat n) 10000 dpos

def ev : Ex → Q
  | .l n => l n
  | .o => ratR.one
  | .z => ratR.zero
  | .add a b => ratR.add (ev a) (ev b)
  | .mul a b => ratR.mul (ev a) (ev b)
  | .neg a => ratR.neg (ev a)

def nu : Ex → Int × Nat
  | .l n => (Int.ofNat n, 10000)
  | .o => (1, 1)
  | .z => (0, 1)
  | .add a b => ((nu a).1 * Int.ofNat (nu b).2 + (nu b).1 * Int.ofNat (nu a).2, (nu a).2 * (nu b).2)
  | .mul a b => ((nu a).1 * (nu b).1, (nu a).2 * (nu b).2)
  | .neg a => (-(nu a).1, (nu a).2)

theorem nu_pos : ∀ e, 0 < (nu e).2
  | .l _ => dpos
  | .o => Nat.succ_pos 0
  | .z => Nat.succ_pos 0
  | .add a b => mul_pos' (nu_pos a) (nu_pos b)
  | .mul a b => mul_pos' (nu_pos a) (nu_pos b)
  | .neg a => nu_pos a

theorem ev_nu : ∀ e, ev e = normQ (nu e).1 (nu e).2 (nu_pos e)
  | .l _ => rfl
  | .o => rfl
  | .z => rfl
  | .add a b => by
    show addQ (ev a) (ev b) = _
    rw [ev_nu a, ev_nu b]
    exact LibRat.add_nn _ _ _ _ _ _
  | .mul a b => by
    show mulQ (ev a) (ev b) = _
    rw [ev_nu a, ev_nu b]
    exact LibRat.mul_nn _ _ _ _ _ _
  | .neg a => by
    show negQ (ev a) = _
    rw [ev_nu a]
    exact neg_n _ _ _

def isN : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem isN_ex : ∀ i : Int, isN i = true → ∃ n : Nat, i = Int.ofNat n
  | .ofNat n, _ => ⟨n, rfl⟩
  | .negSucc _, h => nomatch h

theorem le_dec (a b : Ex) (h : isN (nu (.add b (.neg a))).1 = true) : ratO.le (ev a) (ev b) := by
  obtain ⟨n, hn⟩ := isN_ex _ h
  have q : ratPos.nn (ev (.add b (.neg a))) := by
    rw [ev_nu]
    exact nn_normQ _ ⟨n, hn⟩
  exact q

/-! ## the conditions of one step for fractions -/

abbrev E4 := Ex × Ex × Ex × Ex

def two : Ex := .add .o .o
def sb (a b : Ex) : Ex := .add a (.neg b)
def dfc (x : Ex) : Ex := .add two (.neg (.mul (sb x .o) (sb x .o)))
def lx (u' g u : Ex) : Ex := .add (.mul two u') (.mul g (.mul (sb .o u) (sb .o u)))

def le (a b : Ex) : Bool := isN (nu (.add b (.neg a))).1

/-- all conditions of ClosedStep.Cond -/
def chk (c0 c1 c2 c3 u1 u2 u3 _u4 c0' c1' c2' c3' u1' u2' u3' u4' g1 g2 k : Ex) : List (Ex × Ex) :=
  [(.z, c0), (.z, c1), (.z, c2), (.z, c3), (.z, g1), (.o, g2), (.z, k), (.o, .mul k u1), (.z, u1), (u2, .o), (u3, .o), (.z, u3'), (.z, .mul u3' u1'),
   (two, .mul g1 (dfc c3)), (two, .mul g2 (dfc (.mul c3 k))), (.mul (.mul c0 c0) g1, c0'), (.mul (.mul c1 c1) g1, c1'), (.mul (.mul c2 c2) g1, c2'), (g1, c3'),
   (.mul g2 u1', .mul u1 u1), (lx u2' g1 u2, two), (lx u3' g2 u3, two), (u4', .mul u3' u1')]

def allb : List (Ex × Ex) → Bool
  | [] => true
  | p :: L => le p.1 p.2 && allb L

/-- all inequalities of the list -/
def AllP : List (Ex × Ex) → Prop
  | [] => True
  | p :: L => ratO.le (ev p.1) (ev p.2) ∧ AllP L

theorem allb_p : ∀ L, allb L = true → AllP L
  | [], _ => trivial
  | p :: L, h => by
    have h' : (le p.1 p.2 && allb L) = true := h
    cases e : le p.1 p.2 with
    | true =>
      rw [e] at h'
      exact ⟨le_dec _ _ e, allb_p L h'⟩
    | false =>
      rw [e] at h'
      exact nomatch h'

theorem pos1 (x : Q) (h : ratO.le ratR.one x) : Pos ratR ratO x := ⟨nn_ge x h, fun e => by
  rw [e] at h
  exact HaarGenS.one_ne (ratO.le_antisymm _ _ h one_nn)⟩

theorem cond_of (c0 c1 c2 c3 u1 u2 u3 u4 c0' c1' c2' c3' u1' u2' u3' u4' g1 g2 k : Ex) (h : allb (chk c0 c1 c2 c3 u1 u2 u3 u4 c0' c1' c2' c3' u1' u2' u3' u4' g1 g2 k) = true) :
    Cond (ev c0, ev c1, ev c2, ev c3) (ev u1, ev u2, ev u3, ev u4) (ev c0', ev c1', ev c2', ev c3') (ev u1', ev u2', ev u3', ev u4') (ev g1) (ev g2) (ev k) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, _⟩ := allb_p _ h
  exact ⟨⟨a1, a2, a3, a4⟩, a5, pos1 _ a6, a7, a8, a9, ⟨a10, a11⟩, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩

/-! ## the cycle -/

theorem c1 : Cond (l 10100, l 10100, l 10100, l 10100) (l 9900, l 9900, l 9900, l 9900) (l 10203, l 10203, l 10203, l 10001) (l 9798, l 9999, l 9999, l 9797) (l 10001) (l 10003) (l 10102) :=
  cond_of (.l 10100) (.l 10100) (.l 10100) (.l 10100) (.l 9900) (.l 9900) (.l 9900) (.l 9900) (.l 10203) (.l 10203) (.l 10203) (.l 10001) (.l 9798) (.l 9999) (.l 9999) (.l 9797) (.l 10001) (.l 10003) (.l 10102) (by decide +kernel)

theorem c2 : Cond (l 10203, l 10203, l 10001, l 10203) (l 9999, l 9798, l 9797, l 9999) (l 10414, l 10414, l 10006, l 10003) (l 9995, l 9997, l 9997, l 9992) (l 10003) (l 10003) (l 10002) :=
  cond_of (.l 10203) (.l 10203) (.l 10001) (.l 10203) (.l 9999) (.l 9798) (.l 9797) (.l 9999) (.l 10414) (.l 10414) (.l 10006) (.l 10003) (.l 9995) (.l 9997) (.l 9997) (.l 9992) (.l 10003) (.l 10003) (.l 10002) (by decide +kernel)

theorem c3 : Cond (l 10003, l 10006, l 10414, l 10414) (l 9995, l 9997, l 9997, l 9992) (l 10016, l 10022, l 10855, l 10009) (l 9981, l 9999, l 9999, l 9980) (l 10009) (l 10009) (l 10006) :=
  cond_of (.l 10003) (.l 10006) (.l 10414) (.l 10414) (.l 9995) (.l 9997) (.l 9997) (.l 9992) (.l 10016) (.l 10022) (.l 10855) (.l 10009) (.l 9981) (.l 9999) (.l 9999) (.l 9980) (.l 10009) (.l 10009) (.l 10006) (by decide +kernel)

theorem c4 : Cond (l 10022, l 10016, l 10009, l 10855) (l 9999, l 9981, l 9980, l 9999) (l 10082, l 10070, l 10056, l 10037) (l 9961, l 9999, l 9999, l 9960) (l 10037) (l 10037) (l 10002) :=
  cond_of (.l 10022) (.l 10016) (.l 10009) (.l 10855) (.l 9999) (.l 9981) (.l 9980) (.l 9999) (.l 10082) (.l 10070) (.l 10056) (.l 10037) (.l 9961) (.l 9999) (.l 9999) (.l 9960) (.l 10037) (.l 10037) (.l 10002) (by decide +kernel)

/-- weaker constants -/
theorem weak (g : Q) (hg : ratO.le ratR.zero g) (r : St) (c u c' u' : Q × Q × Q × Q) (h : Sta g r c u)
    (h0 : ratO.le c.1 c'.1) (h1 : ratO.le c.2.1 c'.2.1) (h2 : ratO.le c.2.2.1 c'.2.2.1) (h3 : ratO.le c.2.2.2 c'.2.2.2)
    (k1 : ratO.le u'.1 u.1) (k2 : ratO.le u'.2.1 u.2.1) (k3 : ratO.le u'.2.2.1 u.2.2.1) (k4 : ratO.le u'.2.2.2 u.2.2.2) : Sta g r c' u' := by
  have B : ∀ F, Nb (PF (bb r) F (b2 g)) := fun F => pf_nb (bb r) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F (b2 g) (b2_nn g hg)
  exact {
    l0 := le_tran _ _ _ h.l0 (cm_mono _ _ h0 _ (B _))
    l1 := le_tran _ _ _ h.l1 (cm_mono _ _ h1 _ (B _))
    l2 := le_tran _ _ _ h.l2 (cm_mono _ _ h2 _ (B _))
    l3 := le_tran _ _ _ h.l3 (cm_mono _ _ h3 _ (B _))
    rp := le_tran _ _ _ (cm_mono _ _ k1 _ (B _)) h.rp
    rq := le_tran _ _ _ (cm_mono _ _ k2 _ (B _)) h.rq
    sp := le_tran _ _ _ (cm_mono _ _ k3 _ (B _)) h.sp
    sq := le_tran _ _ _ (cm_mono _ _ k4 _ (B _)) h.sq }

/-- **the finite condition on one box** -/
def Start (g : Q) (r : St) : Prop := Sta g r (l 10100, l 10100, l 10100, l 10100) (l 9900, l 9900, l 9900, l 9900)

/-- all four sides doubled -/
def d4 (r : St) : St := (dd r.1, dd r.2.1, dd r.2.2.1, dd r.2.2.2)

theorem ld (a b : Nat) (h : le (.l a) (.l b) = true) : ratO.le (l a) (l b) := le_dec (.l a) (.l b) h

section
variable (g : Q) (hg : ratO.le ratR.zero g)

include hg in
/-- **one cycle** -/
theorem cyc (r : St) (h : Start g r) : Start g (d4 r) := by
  obtain ⟨a, b, d, t⟩ := r
  have h1 := step3 g hg (a, b, d, t) _ _ _ _ _ _ _ h c1
  have h2 := ex_a g _ _ _ h1
  have h3 := step3 g hg (b, a, dd t, d) _ _ _ _ _ _ _ h2 c2
  have h4 := ex_a g _ _ _ (ex_b g _ _ _ h3)
  have h5 := step3 g hg (dd d, dd t, a, b) _ _ _ _ _ _ _ h4 c3
  have h6 := ex_a g _ _ _ h5
  have h7 := step3 g hg (dd t, dd d, dd b, a) _ _ _ _ _ _ _ h6 c4
  have h8 := ex_a g _ _ _ (ex_b g _ _ _ h7)
  exact weak g hg (dd a, dd b, dd d, dd t) _ _ _ _ h8 (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

def it (r : St) : Nat → St
  | 0 => r
  | j + 1 => d4 (it r j)

include hg in
/-- **all larger boxes** -/
theorem all_box (r : St) (h : Start g r) : ∀ j, Start g (it r j)
  | 0 => h
  | j + 1 => cyc g hg _ (all_box r h j)

/-! ## the ratio behind the coupling -/

def dn (n : Nat) : Nat → Nat
  | 0 => n
  | j + 1 => dd (dn n j)

theorem it_box (n : Nat) : ∀ j, it (n, n, n, dd n) j = (dn n j, dn n j, dn n j, dd (dn n j))
  | 0 => rfl
  | j + 1 => congrArg d4 (it_box n j)

theorem sd_dd (n : Nat) : sd (dd n) = sd n * 2 := by
  show n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1 + 1 = (n + n + 1 + (n + n + 1) + 1 + 1) * 2
  lib_nat

theorem sd_pow (n k : Nat) (h : sd n = 2 ^ k) : ∀ j, sd (dn n j) = 2 ^ (k + j)
  | 0 => h
  | j + 1 => (sd_dd (dn n j)).trans (congrArg (fun x => x * 2) (sd_pow n k h j))

theorem bb_pow (n k : Nat) (h : sd n = 2 ^ k) : bb (n, n, n, dd n) = (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ (k + 1)) := by
  show (sd n, sd n, sd n, sd (dd n)) = _
  rw [sd_dd, h]
  rfl

theorem pf_box (k : Nat) (F : List (Nat × Nat)) (β : Q) (m : Nat) :
    PF (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ (k + 1)) F β m = ratR.mul (ExpRat.cfQ (od m)) (TZ SU2 haarSU2 HaarOKSU2.haar_ok F k β (od m)) :=
  congrArg (ratR.mul _) (GBox.zg_box F k β (od m))

include hg in
/-- **the ratio stays above 99/100 in all larger boxes** -/
theorem rat_all (k n : Nat) (hn : sd n = 2 ^ k) (h : Start g (n, n, n, dd n)) (j : Nat) :
    Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + j) (b2 g) (od m)) := by
  have s := all_box g hg _ h j
  rw [it_box] at s
  have e := bb_pow (dn n j) (k + j) (sd_pow n k hn j)
  have big : Big (bb (dn n j, dn n j, dn n j, dd (dn n j))) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have p := s.sp
  rw [e] at p big
  refine le_cancel _ _ (PF (2 ^ (k + j), 2 ^ (k + j), 2 ^ (k + j), 2 ^ (k + j + 1)) Fp (b2 g)) ratR.one one_pos (zn_low _ big _ _) (le_cg _ _ _ _ (fun m => ratR.mul_comm _ _) (fun m => ?_) p)
  rw [pf_box, pf_box]
  have i : ratR.mul (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) (od m)) (invQ (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) (od m))) = ratR.one :=
    mul_invQ _ (TwistBox.tz_pos SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) m).2
  show _ = ratR.mul (ratR.mul (ExpRat.cfQ (od m)) (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) (od m)))
    (ratR.mul (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2), (0, 3)] (k + j) (b2 g) (od m)) (invQ (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) (od m))))
  generalize invQ (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) (od m)) = v at i ⊢
  generalize TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] (k + j) (b2 g) (od m) = w at i ⊢
  generalize TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2), (0, 3)] (k + j) (b2 g) (od m) = z
  generalize ExpRat.cfQ (od m) = c
  refine Eq.symm (Eq.trans (b := ratR.mul (ratR.mul c z) (ratR.mul w v)) (by lib_ring) ?_)
  rw [i]
  lib_ring

end

/-- **the open statement**: at every coupling some box of side 2^k, k ≥ 2, satisfies Start -/
def StartCell : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k n, sd n = 2 ^ k ∧ Start g (n, n, n, dd n)

/-- what it gives: at every coupling the ratio is at least 99/100 in all boxes from some size on -/
theorem start_use (h : StartCell) (g : Q) (hg : ratO.le ratR.zero g) : ∃ k, ∀ j, Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + j) (b2 g) (od m)) := by
  obtain ⟨k, n, hn, s⟩ := h g hg
  exact ⟨k, rat_all g hg k n hn s⟩

end ClosedCyc

#print axioms ClosedCyc.ev_nu
#print axioms ClosedCyc.le_dec
#print axioms ClosedCyc.cond_of
#print axioms ClosedCyc.c1
#print axioms ClosedCyc.c4
#print axioms ClosedCyc.cyc
#print axioms ClosedCyc.all_box
#print axioms ClosedCyc.rat_all
#print axioms ClosedCyc.start_use
