/-
  lib/acc/AccListed.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the seed
  sums of the Beigel–Tarui chain (AccRSCount.cntV, AccRSRounds.cntT, AccGoodMajor.cntP) are sums over explicit lists,
  so the seeds can be numbered σ < S and placed side by side (AccSeedPar2).
    sumL, Listed Op l    Op P = Σ_{x ∈ l} P x for every P
    listed_sumN          AccRSCount.sumN n is the sum over [0, n)
    listed_cons          Op1 (a ↦ Op2 (as ↦ P (a :: as))) is the sum over the list of all a :: as
    listed_cntV, listed_cntT, listed_cntP     the three seed sums
    sumL_nth             Σ_{x ∈ l} P x = Σ_{σ < length l} P (nth l σ)   (sumI: top index first, as AccSeedTop.sumO)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedPar2

namespace LibAccListed
open LibAccRSCount LibAccRSRounds LibAccGoodMajor

def sumL {X : Type} (P : X → Nat) : List X → Nat
  | [] => 0
  | x :: l => P x + sumL P l

def Listed {X : Type} (Op : (X → Nat) → Nat) (l : List X) : Prop := ∀ P, Op P = sumL P l

theorem sumL_app {X : Type} (P : X → Nat) : ∀ a b : List X, sumL P (a ++ b) = sumL P a + sumL P b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show P x + sumL P (a ++ b) = P x + sumL P a + sumL P b
    rw [sumL_app P a b]
    generalize P x = p; generalize sumL P a = q; generalize sumL P b = r
    lib_nat

def rangeL : Nat → List Nat
  | 0 => []
  | n + 1 => rangeL n ++ [n]

theorem listed_sumN (n : Nat) : Listed (sumN n) (rangeL n) := by
  intro P
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumN n P + P n = sumL P (rangeL n ++ [n])
    rw [sumL_app, ← ih]; show sumN n P + P n = sumN n P + (P n + 0); rfl

def consL {X : Type} (l1 : List X) (l2 : List (List X)) : List (List X) :=
  match l1 with
  | [] => []
  | a :: l => (l2.map (fun as => a :: as)) ++ consL l l2

theorem sumL_map {X : Type} (a : X) (P : List X → Nat) : ∀ l2 : List (List X),
    sumL P (l2.map (fun as => a :: as)) = sumL (fun as => P (a :: as)) l2
  | [] => rfl
  | as :: l2 => by
    show P (a :: as) + sumL P (l2.map (fun as => a :: as)) = P (a :: as) + sumL (fun as => P (a :: as)) l2
    rw [sumL_map a P l2]

theorem sumL_consL {X : Type} (P : List X → Nat) (l2 : List (List X)) : ∀ l1 : List X,
    sumL P (consL l1 l2) = sumL (fun a => sumL (fun as => P (a :: as)) l2) l1
  | [] => rfl
  | a :: l => by
    show sumL P ((l2.map (fun as => a :: as)) ++ consL l l2) = _ + _
    rw [sumL_app, sumL_map, sumL_consL P l2 l]

theorem sumL_congr {X : Type} (F G : X → Nat) (h : ∀ x, F x = G x) : ∀ l : List X, sumL F l = sumL G l
  | [] => rfl
  | x :: l => by show F x + sumL F l = G x + sumL G l; rw [h x, sumL_congr F G h l]

/-- **Products of listed sums are listed.** -/
theorem listed_cons {X : Type} (Op1 : (X → Nat) → Nat) (l1 : List X) (h1 : Listed Op1 l1)
    (Op2 : (List X → Nat) → Nat) (l2 : List (List X)) (h2 : Listed Op2 l2) :
    Listed (fun P => Op1 (fun a => Op2 (fun as => P (a :: as)))) (consL l1 l2) := by
  intro P
  show Op1 (fun a => Op2 (fun as => P (a :: as))) = sumL P (consL l1 l2)
  rw [sumL_consL, h1]
  exact sumL_congr _ _ (fun a => h2 (fun as => P (a :: as))) l1

def vecL (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => consL (rangeL p) (vecL p n)

theorem listed_cntV (p : Nat) : ∀ n, Listed (cntV p n) (vecL p n)
  | 0 => fun P => by show P [] = P [] + 0; rfl
  | n + 1 => listed_cons (sumN p) (rangeL p) (listed_sumN p) (cntV p n) (vecL p n) (listed_cntV p n)

def tupL (p n : Nat) : Nat → List (List (List Nat))
  | 0 => [[]]
  | t + 1 => consL (vecL p n) (tupL p n t)

theorem listed_cntT (p n : Nat) : ∀ t, Listed (cntT p n t) (tupL p n t)
  | 0 => fun P => by show P [] = P [] + 0; rfl
  | t + 1 => listed_cons (cntV p n) (vecL p n) (listed_cntV p n) (cntT p n t) (tupL p n t) (listed_cntT p n t)

def seedL : List LB → List (List (List (List Nat)))
  | [] => [[]]
  | (((p, n, t), _)) :: Ls => consL (tupL p n t) (seedL Ls)

theorem listed_cntP : ∀ Ls : List LB, Listed (cntP Ls) (seedL Ls)
  | [] => fun P => by show P [] = P [] + 0; rfl
  | (((p, n, t), _)) :: Ls =>
    listed_cons (cntT p n t) (tupL p n t) (listed_cntT p n t) (cntP Ls) (seedL Ls) (listed_cntP Ls)

def nthD {X : Type} (d : X) : List X → Nat → X
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthD d l i

/-- Σ over σ < S, top index first (the order of AccSeedTop.sumO). -/
def sumI (P : Nat → Nat) : Nat → Nat
  | 0 => 0
  | S + 1 => P S + sumI P S

theorem sumI_shift (P : Nat → Nat) : ∀ S, sumI P (S + 1) = P 0 + sumI (fun i => P (i + 1)) S
  | 0 => by show P 0 + 0 = P 0 + 0; rfl
  | S + 1 => by
    show P (S + 1) + sumI P (S + 1) = P 0 + (P (S + 1) + sumI (fun i => P (i + 1)) S)
    rw [sumI_shift P S]
    generalize P (S + 1) = a; generalize P 0 = b; generalize sumI (fun i => P (i + 1)) S = c
    lib_nat

theorem sumL_nth {X : Type} (d : X) (P : X → Nat) : ∀ l : List X, sumL P l = sumI (fun σ => P (nthD d l σ)) l.length
  | [] => rfl
  | x :: l => by
    show P x + sumL P l = sumI (fun σ => P (nthD d (x :: l) σ)) (l.length + 1)
    rw [sumI_shift, sumL_nth d P l]; rfl

end LibAccListed

#print axioms LibAccListed.sumL_app
#print axioms LibAccListed.listed_sumN
#print axioms LibAccListed.sumL_map
#print axioms LibAccListed.sumL_consL
#print axioms LibAccListed.sumL_congr
#print axioms LibAccListed.listed_cons
#print axioms LibAccListed.listed_cntV
#print axioms LibAccListed.listed_cntT
#print axioms LibAccListed.listed_cntP
#print axioms LibAccListed.sumI_shift
#print axioms LibAccListed.sumL_nth
