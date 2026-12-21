/-
  T330 piece 2258. found/Pnp2258 -- the bridge from window 4's point count to the count used by the oracle
  gap theorem (Pnp2256).

  Window 4 counts the points where the oracle O differs from evM P as cntB c (polysL els m) (all
  coordinate lists of length m over els, first coordinate outermost), with the equality test of a decidable
  field. consA, bindA, polysL and cntB here are copies of window 4's definitions (LibAccLineFit,
  LibAccMajVote), and cntB_polysL shows that this count is the tsum count of Pnp2239. For any Boolean
  equality test e that decides equality, e agrees with eqR K deq (eq_eqR), so the hypothesis hB of
  Pnp2256.orc_no follows from window 4's count bound (hB_of_cntB).
    * consA, bindA, polysL, cntB, cntB_app, cntB_consA, cntB_bindA, cntB_polysL, cntB_congr, eq_eqR,
      hB_of_cntB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2257

namespace Found.Pnp2258

set_option autoImplicit false

open DetChain
open Found.Pnp2228 (cnt sumN sumN_congr)
open Found.Pnp2239 (tsum)
open Found.Pnp2244 (MP evM)
open Found.Pnp2252 (eqR eqR_t eqR_refl)

variable {R : Type}

/-- Copy of LibAccLineFit.consA: put a in front of every list. -/
def consA (a : R) : List (List R) -> List (List R)
  | [] => []
  | p :: ps => (a :: p) :: consA a ps

/-- Copy of LibAccLineFit.bindA. -/
def bindA (ps : List (List R)) : List R -> List (List R)
  | [] => []
  | a :: els => consA a ps ++ bindA ps els

/-- Copy of LibAccLineFit.polysL: all coordinate lists of length n over els, first coordinate outermost. -/
def polysL (els : List R) : Nat -> List (List R)
  | 0 => [[]]
  | n + 1 => bindA (polysL els n) els

/-- Copy of LibAccMajVote.cntB: the number of list entries where c is true. -/
def cntB {X : Type} (c : X -> Bool) : List X -> Nat
  | [] => 0
  | x :: xs => (match c x with | true => 1 | false => 0) + cntB c xs

theorem cntB_app {X : Type} (c : X -> Bool) : forall l1 l2 : List X, cntB c (l1 ++ l2) = cntB c l1 + cntB c l2
  | [], l2 => (Nat.zero_add _).symm
  | x :: l1, l2 => by
    show (match c x with | true => 1 | false => 0) + cntB c (l1 ++ l2) = ((match c x with | true => 1 | false => 0) + cntB c l1) + cntB c l2
    rw [cntB_app c l1 l2]
    exact (Nat.add_assoc _ _ _).symm

theorem cntB_consA (c : List R -> Bool) (a : R) : forall ps : List (List R),
    cntB c (consA a ps) = cntB (fun p => c (a :: p)) ps
  | [] => rfl
  | p :: ps => by
    show (match c (a :: p) with | true => 1 | false => 0) + cntB c (consA a ps) =
      (match c (a :: p) with | true => 1 | false => 0) + cntB (fun p => c (a :: p)) ps
    rw [cntB_consA c a ps]

theorem cntB_bindA (c : List R -> Bool) (ps : List (List R)) : forall els : List R,
    cntB c (bindA ps els) = sumN (fun a => cntB (fun p => c (a :: p)) ps) els
  | [] => rfl
  | a :: els => by
    show cntB c (consA a ps ++ bindA ps els) = cntB (fun p => c (a :: p)) ps + sumN (fun a => cntB (fun p => c (a :: p)) ps) els
    rw [cntB_app, cntB_consA, cntB_bindA c ps els]

/-- Window 4's count over polysL is the tsum count. -/
theorem cntB_polysL (els : List R) : forall (m : Nat) (c : List R -> Bool),
    cntB c (polysL els m) = tsum els m (fun x => cnt (c x))
  | 0, c => by
    show (match c [] with | true => 1 | false => 0) + 0 = cnt (c [])
    cases c [] <;> rfl
  | m + 1, c => by
    show cntB c (bindA (polysL els m) els) = sumN (fun a => tsum els m (fun xs => cnt (c (a :: xs)))) els
    rw [cntB_bindA]
    exact sumN_congr _ _ (fun a => cntB_polysL els m (fun p => c (a :: p))) els

theorem cntB_congr {X : Type} (c c' : X -> Bool) (h : forall x, c x = c' x) : forall l : List X, cntB c l = cntB c' l
  | [] => rfl
  | x :: l => by
    show (match c x with | true => 1 | false => 0) + cntB c l = (match c' x with | true => 1 | false => 0) + cntB c' l
    rw [h x, cntB_congr c c' h l]

/-- Any Boolean test deciding equality agrees with eqR. -/
theorem eq_eqR (K : CRing R) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (e : R -> R -> Bool) (he : forall a b, e a b = true <-> a = b) (a b : R) : e a b = eqR K deq a b := by
  cases h1 : e a b with
  | true =>
    have hab : a = b := (he a b).1 h1
    rw [hab]
    exact (eqR_refl K deq hdeq b).symm
  | false =>
    cases h2 : eqR K deq a b with
    | false => rfl
    | true =>
      have hab : a = b := eqR_t K deq hdeq a b h2
      have h3 : e a b = true := (he a b).2 hab
      rw [h1] at h3
      exact Bool.noConfusion h3

/-- The hypothesis hB of Pnp2256.orc_no from window 4's count of disagreements. -/
theorem hB_of_cntB (K : CRing R) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (e : R -> R -> Bool) (he : forall a b, e a b = true <-> a = b) (els : List R) (F : Nat)
    (O : List R -> R) (P : MP R F) (B : Nat)
    (hc : cntB (fun x => !(e (O x) (evM K F P x))) (polysL els F) <= B) :
    tsum els F (fun x => cnt (!(eqR K deq (O x) (evM K F P x)))) <= B := by
  rw [<- cntB_polysL els F (fun x => !(eqR K deq (O x) (evM K F P x)))]
  rw [<- cntB_congr _ _ (fun x => congrArg (fun t => !t) (eq_eqR K deq hdeq e he (O x) (evM K F P x))) (polysL els F)]
  exact hc

end Found.Pnp2258

#print axioms Found.Pnp2258.consA
#print axioms Found.Pnp2258.bindA
#print axioms Found.Pnp2258.polysL
#print axioms Found.Pnp2258.cntB
#print axioms Found.Pnp2258.cntB_app
#print axioms Found.Pnp2258.cntB_consA
#print axioms Found.Pnp2258.cntB_bindA
#print axioms Found.Pnp2258.cntB_polysL
#print axioms Found.Pnp2258.cntB_congr
#print axioms Found.Pnp2258.eq_eqR
#print axioms Found.Pnp2258.hB_of_cntB
