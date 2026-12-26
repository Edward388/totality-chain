/-
  lib/acc/AccIndep6Circ.lean — T46 shared library, P vs NP cell 5' (round 1239, circuit link of AccIndep6).
  For depth-2 circuits of standard MOD_6 gates whose top reads the number of gates on modulo 6 and computes the second
  count bit: indep6_circ, no six positions are pairwise read by no common gate (at an input x0 that is 0 there).
  Pieces: AddInv (the effect of one position is the same at two inputs), addInv_trans, addInv_one (via sq_add),
  md_T (step dp mod 6), conv (subset conditions SatX to AccIndep6Sem.Sat), satX_hc.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIndep6Sem
import lib.acc.AccPairDelta6
namespace LibAccIndep6Circ
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccSqAdd (setB noPair sq_add setB_comm)

/-- Gates on with position p set to 1 / to 0. -/
def T (G : List (List Nat × Nat)) (p : Nat) (y : List Bool) : Nat := cntGW G (setB y p true)
def F (G : List (List Nat × Nat)) (p : Nat) (y : List Bool) : Nat := cntGW G (setB y p false)

/-- The effect of switching p on is the same at y and y'. -/
def AddInv (G : List (List Nat × Nat)) (p : Nat) (y y' : List Bool) : Prop := T G p y + F G p y' = F G p y + T G p y'

theorem addInv_refl (G : List (List Nat × Nat)) (p : Nat) (y : List Bool) : AddInv G p y y := Nat.add_comm _ _

theorem addInv_trans (G : List (List Nat × Nat)) (p : Nat) (y z w : List Bool) (h1 : AddInv G p y z)
    (h2 : AddInv G p z w) : AddInv G p y w := by
  unfold AddInv at *
  apply LibAccPairDelta.add_rc _ _ (F G p z + T G p z)
  have e : T G p y + F G p w + (F G p z + T G p z) = (T G p y + F G p z) + (T G p z + F G p w) := by lib_nat
  have e' : F G p y + T G p w + (F G p z + T G p z) = (F G p y + T G p z) + (F G p z + T G p w) := by lib_nat
  rw [e, e', h1, h2]

/-- Changing one position q that shares no gate with p keeps the effect of p. -/
theorem addInv_one (G : List (List Nat × Nat)) (p q : Nat) (hpq : p ≠ q) (hnp : noPair p q G) (y : List Bool)
    (a b : Bool) : AddInv G p (setB y q a) (setB y q b) := by
  unfold AddInv T F
  rw [setB_comm y q p a true (Ne.symm hpq),
    setB_comm y q p b false (Ne.symm hpq), setB_comm y q p a false (Ne.symm hpq), setB_comm y q p b true (Ne.symm hpq)]
  have s := sq_add p q hpq y G hnp
  cases a <;> cases b
  · exact Nat.add_comm _ _
  · exact s.symm.trans (Nat.add_comm (cntGW G (setB (setB y p true) q true)) (cntGW G (setB (setB y p false) q false)))
  · first
    | exact s
    | exact (Nat.add_comm _ _).trans (s.trans (Nat.add_comm _ _))
    | exact s.trans (Nat.add_comm _ _)
  · exact Nat.add_comm _ _

open LibMod (md_add_l md_add_r md_add_mul)
open LibAccIndep6Sem (Sat AllLt six_pos indep6)

/-- The step of position p, read at the base x0. -/
def dp (G : List (List Nat × Nat)) (x0 : List Bool) (p : Nat) : Nat := md 6 (T G p x0 + 5 * F G p x0)

theorem dp_lt (G : List (List Nat × Nat)) (x0 : List Bool) (p : Nat) : dp G x0 p < 6 := LibMod.md_lt six_pos _

theorem md_T (G : List (List Nat × Nat)) (p : Nat) (x0 y : List Bool) (h : AddInv G p x0 y) :
    md 6 (T G p y) = md 6 (F G p y + dp G x0 p) := by
  unfold dp AddInv at *
  rw [md_add_r six_pos]
  generalize T G p x0 = a at *
  generalize F G p x0 = b at *
  generalize T G p y = t at *
  generalize F G p y = f at *
  rw [show f + (a + 5 * b) = (a + f) + 5 * b by lib_nat, h, show b + t + 5 * b = t + 6 * b by lib_nat,
    md_add_mul six_pos]

/-- p differs from every q in qs and shares no gate with it. -/
def Hd (G : List (List Nat × Nat)) (p : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => (p ≠ q ∧ noPair p q G ∧ noPair q p G) ∧ Hd G p qs

/-- Pairwise distinct positions, pairwise without a common gate. -/
def PW (G : List (List Nat × Nat)) : List Nat → Prop
  | [] => True
  | p :: ps => Hd G p ps ∧ PW G ps

/-- y is 0 at every position of ps. -/
def Zs (y : List Bool) : List Nat → Prop
  | [] => True
  | p :: ps => setB y p false = y ∧ Zs y ps

/-- The effect of every position of ps is the same at x0 and y. -/
def AI (G : List (List Nat × Nat)) (x0 y : List Bool) : List Nat → Prop
  | [] => True
  | p :: ps => AddInv G p x0 y ∧ AI G x0 y ps

def dsOf (G : List (List Nat × Nat)) (x0 : List Bool) : List Nat → List Nat
  | [] => []
  | p :: ps => dp G x0 p :: dsOf G x0 ps

/-- All subsets of ps, starting from y with count c. -/
def SatX (G : List (List Nat × Nat)) (ψ bb : Nat → Bool) : List Nat → List Bool → Nat → Prop
  | [], y, c => ψ (md 6 (cntGW G y)) = bb c
  | p :: ps, y, c => SatX G ψ bb ps (setB y p false) c ∧ SatX G ψ bb ps (setB y p true) (c + 1)

theorem zs_set (G : List (List Nat × Nat)) (p : Nat) (b : Bool) : ∀ (ps : List Nat) (y : List Bool), Hd G p ps →
    Zs y ps → Zs (setB y p b) ps
  | [], _, _, _ => trivial
  | q :: qs, y, h, hz => ⟨by rw [setB_comm y p q b false h.1.1, hz.1], zs_set G p b qs y h.2 hz.2⟩

theorem ai_set (G : List (List Nat × Nat)) (x0 : List Bool) (p : Nat) (b : Bool) (y : List Bool)
    (hy : setB y p false = y) : ∀ ps : List Nat, Hd G p ps → AI G x0 y ps → AI G x0 (setB y p b) ps
  | [], _, _ => trivial
  | q :: qs, h, ha => by
    have e := addInv_one G q p (Ne.symm h.1.1) h.1.2.2 y false b
    rw [hy] at e
    exact ⟨addInv_trans G q x0 y _ ha.1 e, ai_set G x0 p b y hy qs h.2 ha.2⟩

theorem conv (G : List (List Nat × Nat)) (ψ bb : Nat → Bool) (x0 : List Bool) :
    ∀ (ps : List Nat) (y : List Bool) (v c : Nat), PW G ps → Zs y ps → AI G x0 y ps →
      md 6 v = md 6 (cntGW G y) → SatX G ψ bb ps y c → Sat ψ bb (dsOf G x0 ps) v c
  | [], y, v, c, _, _, _, hv, h => by
    show ψ (md 6 v) = bb c
    rw [hv]; exact h
  | p :: ps, y, v, c, hp, hz, ha, hv, h => by
    have h0 := h.1
    rw [hz.1] at h0
    refine ⟨conv G ψ bb x0 ps y v c hp.2 hz.2 ha.2 hv h0, ?_⟩
    refine conv G ψ bb x0 ps (setB y p true) (v + dp G x0 p) (c + 1) hp.2 (zs_set G p true ps y hp.1 hz.2)
      (ai_set G x0 p true y hz.1 ps hp.1 ha.2) ?_ h.2
    have m := md_T G p x0 y ha.1
    unfold T F at m
    rw [hz.1] at m
    rw [m, ← md_add_l six_pos, hv, md_add_l six_pos]

open LibAccUncSens (len_setB cnt_set)
open LibAccB2Walsh (cntB)
open LibAccE2Polar (e2)

/-- Every position of ps is below n. -/
def LtL (n : Nat) : List Nat → Prop
  | [] => True
  | p :: ps => p < n ∧ LtL n ps

theorem satX_hc (G : List (List Nat × Nat)) (ψ : Nat → Bool) (n : Nat)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x)) = e2 x) :
    ∀ (ps : List Nat) (y : List Bool), PW G ps → y.length = n → Zs y ps → LtL n ps →
      SatX G ψ (fun c => LibAccB2Walsh.par (LibAccXm6Sep.ch2 c)) ps y (cntB y)
  | [], y, _, hy, _, _ => hc y hy
  | p :: ps, y, hp, hy, hz, hl => by
    refine ⟨?_, ?_⟩
    · rw [hz.1]; exact satX_hc G ψ n hc ps y hp.2 hy hz.2 hl.2
    · have e := cnt_set y p (by rw [hy]; exact hl.1)
      rw [hz.1] at e
      rw [← e]
      exact satX_hc G ψ n hc ps (setB y p true) hp.2 (by rw [len_setB]; exact hy) (zs_set G p true ps y hp.1 hz.2) hl.2

theorem len_dsOf (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ ps : List Nat, (dsOf G x0 ps).length = ps.length
  | [] => rfl
  | _ :: ps => by show (dsOf G x0 ps).length + 1 = ps.length + 1; rw [len_dsOf G x0 ps]

theorem lt_dsOf (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ ps : List Nat, AllLt (dsOf G x0 ps)
  | [] => trivial
  | p :: ps => ⟨dp_lt G x0 p, lt_dsOf G x0 ps⟩

theorem ai_refl (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ ps : List Nat, AI G x0 x0 ps
  | [] => trivial
  | p :: ps => ⟨addInv_refl G p x0, ai_refl G x0 ps⟩

/-- **indep6_circ.** If a top reading the number of gates on modulo 6 computes the second count bit on inputs of
    length n, there are no six positions below n, pairwise distinct and pairwise read by no common gate, at which
    some input x0 of length n is 0. -/
theorem indep6_circ (n : Nat) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x)) = e2 x) (x0 : List Bool) (hx : x0.length = n)
    (ps : List Nat) (hl : ps.length = 6) (hp : PW G ps) (hz : Zs x0 ps) (hlt : LtL n ps) : False :=
  indep6 ψ (fun c => LibAccB2Walsh.par (LibAccXm6Sep.ch2 c)) LibAccTwoStep.par_ch2_two (dsOf G x0 ps)
    (by rw [len_dsOf]; exact hl) (lt_dsOf G x0 ps) (cntGW G x0) (cntB x0)
    (conv G ψ _ x0 ps x0 (cntGW G x0) (cntB x0) hp hz (ai_refl G x0 ps) rfl (satX_hc G ψ n hc ps x0 hp hx hz hlt))

end LibAccIndep6Circ

#print axioms LibAccIndep6Circ.addInv_refl
#print axioms LibAccIndep6Circ.addInv_trans
#print axioms LibAccIndep6Circ.addInv_one
#print axioms LibAccIndep6Circ.dp_lt
#print axioms LibAccIndep6Circ.md_T
#print axioms LibAccIndep6Circ.zs_set
#print axioms LibAccIndep6Circ.ai_set
#print axioms LibAccIndep6Circ.conv
#print axioms LibAccIndep6Circ.satX_hc
#print axioms LibAccIndep6Circ.len_dsOf
#print axioms LibAccIndep6Circ.lt_dsOf
#print axioms LibAccIndep6Circ.ai_refl
#print axioms LibAccIndep6Circ.indep6_circ
