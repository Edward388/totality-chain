/-
  T330 piece 60. found/Pnp60 -- the Cook-Levin theorem with the reduction computed by a
  concrete machine in polynomial time (CL3c, 18; closes O3 in the form of Pnp18).

  For a language L verified by a one-tape Turing machine M (Pnp12-14) with polynomial
  bounds W(n) = p0 + 1 + eR(n) + 1, T(n) = eT(n) (the assumptions of Pnp18.cl1, for every
  input), the reduction x |-> red x (the tableau CNF) is computed by one fixed concrete
  track machine TMred = mach RED R |RED| (Pnp56) from the start tape of x (Pnp58), and:
    * cook_levin: for every input l there is K <= pe (tmE redPE) |l| such that after K steps
      TMred has its head at 0, is in the halting state of RED, and carries enc (red l) laid
      on the output tracks (register 16); and L l holds iff red l is satisfiable;
    * out_unique: the laid output determines the CNF (Lay determines the list; Pnp19 enc_inj).
  The bound pe (tmE redPE) is one polynomial expression of |l| (Pnp3.PE), fixed by M and the
  bounds. Relativizes (a tool; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Pnp59
import found.Pnp18

namespace Found.Pnp60

open Found.Pnp3 (PE pe)
open Found.Pnp7 (nthd)
open Found.Pnp12 (TM rule)
open Found.Pnp13 (TC Inside)
open Found.Pnp14 (InputOK)
open Found.Pnp19 (encCNF)
open Found.Pnp32 (inpOf)
open Found.Pnp37 (redP)
open Found.Pnp42 (redPE)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp47 (Lay)
open Found.Pnp52 (rv)
open Found.Pnp56
open Found.Pnp58
open Found.Pnp59

/-- The register program of the reduction, its register bound and its track machine. -/
def RED (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) : List Found.Pnp20.Ins :=
  redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT

def RR (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) : Nat :=
  14 + (sumR (RED M p0 q0 s eR eT) + 3)

def TMred (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) : TMk :=
  mach (RED M p0 q0 s eR eT) (RR M p0 q0 s eR eT) (RED M p0 q0 s eR eT).length

def startRed (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) (l : List Bool) : TCk :=
  TCk.mk (startT (RR M p0 q0 s eR eT) (inpR l)) 0 (code (RED M p0 q0 s eR eT).length 0)

/-- The verifier bounds of Pnp18.cl1 at input l. -/
def Wn (p0 : Nat) (eR : PE) (l : List Bool) : Nat := p0 + 1 + pe eR l.length + 1
def Tn (eT : PE) (l : List Bool) : Nat := pe eT l.length

def Verifies (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) (L : List Bool -> Prop) : Prop :=
  forall l, p0 + 2 < Wn p0 eR l /\
    (forall tape : Nat -> Bool, Inside M (Wn p0 eR l) (Tn eT l) (TC.mk tape (p0 + 1) q0)) /\
    (L l <-> Exists fun tape : Nat -> Bool => InputOK tape (inpOf s l) /\ tape (Wn p0 eR l) = false /\
      (Found.Pnp13.tmRun M (Tn eT l) (TC.mk tape (p0 + 1) q0)).tape 0 = true)

theorem cook_levin (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE)
    (hq0 : q0.length = M.m) (hnext : forall a b, (M.next a b).length = M.m)
    (L : List Bool -> Prop) (hv : Verifies M p0 q0 s eR eT L) (l : List Bool) :
    Exists (fun K =>
      K <= pe (tmE (redPE (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)) l.length /\
      (tmRun (TMred M p0 q0 s eR eT) K (startRed M p0 q0 s eR eT l)).pos = 0 /\
      (tmRun (TMred M p0 q0 s eR eT) K (startRed M p0 q0 s eR eT l)).q =
        code (RED M p0 q0 s eR eT).length (RED M p0 q0 s eR eT).length /\
      Lay (tmRun (TMred M p0 q0 s eR eT) K (startRed M p0 q0 s eR eT l)).tape
        (trA 16) (trV (RR M p0 q0 s eR eT) 16) (0 + 1)
        (rv (encCNF (Found.Pnp18.red M (Wn p0 eR l) (Tn eT l) p0 q0 (inpOf s l))))) /\
    (L l <-> Exists fun v => Found.Pnp8.cnfv v (Found.Pnp18.red M (Wn p0 eR l) (Tn eT l) p0 q0 (inpOf s l)) = true) := by
  refine And.intro (red_tm M p0 q0 s eR eT l) ?_
  have h := hv l
  have c := Found.Pnp18.cl1 M (Wn p0 eR l) (Tn eT l) p0 q0 hq0 hnext h.1 (inpOf s l) h.2.1 (L l) h.2.2
  exact Iff.intro c.1 c.2

/-! ## The output determines the CNF -/

theorem lay_unique (t : Tape) (a v : Nat) : forall (xs ys : List Bool) p,
    Lay t a v p xs -> Lay t a v p ys -> xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys p hx hy
    cases ys with
    | nil => rfl
    | cons y ys =>
      have e1 : t p a = true := hy.1
      have e2 : t p a = false := hx p (Nat.le_refl p)
      rw [e1] at e2
      exact Bool.noConfusion e2
  | cons x xs ih =>
    intro ys p hx hy
    cases ys with
    | nil =>
      have e1 : t p a = true := hx.1
      have e2 : t p a = false := hy p (Nat.le_refl p)
      rw [e1] at e2
      exact Bool.noConfusion e2
    | cons y ys =>
      have ex : x = y := hx.2.1.symm.trans hy.2.1
      rw [ex, ih ys (p + 1) hx.2.2 hy.2.2]

theorem rv_inj : forall (a b : List Bool), rv a = rv b -> a = b := by
  intro a b h
  have ra : Found.Pnp52.rv (Found.Pnp52.rv a) = a := rv_rv a
  have rb : Found.Pnp52.rv (Found.Pnp52.rv b) = b := rv_rv b
  rw [ra.symm, rb.symm, h]
where
  rv_app : forall (l : List Bool) (b : Bool), rv (l ++ [b]) = b :: rv l := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons c l ih =>
      intro b
      show rv (l ++ [b]) ++ [c] = b :: (rv l ++ [c])
      rw [ih b]
      rfl
  rv_rv : forall (l : List Bool), rv (rv l) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      show rv (rv l ++ [c]) = c :: l
      rw [rv_app (rv l) c, ih]

theorem out_unique (t : Tape) (a v p : Nat) (f g : List (List (Bool × Found.Pnp9.V)))
    (hf : Lay t a v p (rv (encCNF f))) (hg : Lay t a v p (rv (encCNF g))) : f = g :=
  Found.Pnp19.enc_inj f g (rv_inj _ _ (lay_unique t a v _ _ p hf hg))

end Found.Pnp60

#print axioms Found.Pnp60.cook_levin
#print axioms Found.Pnp60.lay_unique
#print axioms Found.Pnp60.rv_inj
#print axioms Found.Pnp60.out_unique
