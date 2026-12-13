/-
  T330 piece 1287. found/Pnp1287 -- certified predecessor lists (route (a)-2, step (viii), part (b),
  PNP_MAP note 91 progress 36: the evidence gives for every block j + 1 and every register r < k and
  segment e < 2 a claim C (j + 1) r e = (flag, u) for the last toucher of window segment e of r; the
  predecessor list read off the claims is prP C (j as the stand-in when there is none, as in prH).
  When every claim passes its universal check LCk at every block (Pnp1286), the read list is the
  predecessor list prH of the skeleton (prP_eq), and conversely the true claims pass (cl_true)).

  tp, prC, prP, trueC; prC_eq, prP_eq, clm_true, cl_true.
    * prP, trueC; prP_eq, cl_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1286
import found.Pnp741

namespace Found.Pnp1287

open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP touchH)
open Found.Pnp741 (dflt segT prR prH)
open Found.Pnp1286 (LCk clm lck_iff)

/-- The touch test of segment e of the window of register r of block w. -/
def tp (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (r e w : Nat) : Nat -> Bool :=
  touchH sz H r (segI sz (nthP (H w) r).1 + e)

def prC (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) : Nat -> List Nat
  | 0 => []
  | r + 1 => prC C j r ++ [dflt (clm (C r 0).1 (C r 0).2) j, dflt (clm (C r 1).1 (C r 1).2) j]

/-- The predecessor list read off the claims. -/
def prP (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) : Nat -> List Nat
  | 0 => []
  | j + 1 => j :: prC (C (j + 1)) j k

/-- The true claims. -/
def trueC (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (w r e : Nat) : Prod Bool Nat :=
  match lastB (tp sz H r e w) w with
  | some u => (true, u)
  | none => (false, 0)

theorem prC_eq (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) :
    forall k, (forall r, r < k -> forall e, e < 2 -> lastB (tp sz H r e (j + 1)) (j + 1) = clm (C r e).1 (C r e).2) ->
      prC C j k = prR sz H (j + 1) j k
  | 0, _ => rfl
  | k + 1, h => by
    show prC C j k ++ [_, _] = prR sz H (j + 1) j k ++ [segT sz H k 0 (j + 1) j, segT sz H k 1 (j + 1) j]
    rw [prC_eq sz H C j k (fun r hr e he => h r (Nat.lt_succ_of_lt hr) e he)]
    show _ ++ [dflt (clm (C k 0).1 (C k 0).2) j, dflt (clm (C k 1).1 (C k 1).2) j] =
      _ ++ [dflt (lastB (tp sz H k 0 (j + 1)) (j + 1)) j, dflt (lastB (tp sz H k 1 (j + 1)) (j + 1)) j]
    rw [h k (Nat.lt_succ_self k) 0 (Nat.zero_lt_succ 1), h k (Nat.lt_succ_self k) 1 (Nat.lt_succ_self 1)]

/-- Claims that pass every universal check give the predecessor lists of the skeleton. -/
theorem prP_eq (sz k : Nat) (H : Nat -> List (Prod Nat Nat)) (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (h : forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w') :
    forall j, prP k C j = prH sz k H j
  | 0 => rfl
  | j + 1 => congrArg (List.cons j) (prC_eq sz H (C (j + 1)) j k (fun r hr e he =>
      (lck_iff _ (j + 1) _ _).mp (fun w' => h j r e w' hr he)))

theorem clm_true (o : Option Nat) : clm (match o with | some u => (true, u) | none => (false, 0)).1
    (match o with | some u => (true, u) | none => (false, 0)).2 = o := by
  cases o with
  | none => rfl
  | some u => rfl

/-- The true claims pass every universal check. -/
theorem cl_true (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (j r e w' : Nat) :
    LCk (tp sz H r e (j + 1)) (j + 1) (trueC sz H (j + 1) r e).1 (trueC sz H (j + 1) r e).2 w' :=
  (lck_iff _ (j + 1) _ _).mpr (clm_true _).symm w'

end Found.Pnp1287

#print axioms Found.Pnp1287.prC_eq
#print axioms Found.Pnp1287.prP_eq
#print axioms Found.Pnp1287.clm_true
#print axioms Found.Pnp1287.cl_true
