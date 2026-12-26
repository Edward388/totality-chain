/-
  T330 piece 2787. found/Pnp2787 -- H67 path (i), piece K6f-21h1: the value bit of the fill point.
  The fill formulas of Pnp2777 select the first point y of pts whose disagreement bit is on (else d). The same
  selectors pick the value formula F y of that point (selF): its value is f of the selected point whenever every
  F y (and the default Dv) evaluates to f (sel_val). With the table formula tbF base of Pnp2781 this is the f-bit of
  the fill point, read from the input; so the fill point and its value form one more point record for the final
  context Q = ps ++ [fill].
    * selF, sel_val, sel_first, fillHV, fillHV_val.
  CIC dependence: none.
-/
import found.Pnp2785
namespace Found.Pnp2787
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)

/-- Select the value formula of the first point whose selector is on. -/
def selF (Dv : V) (F : List Bool -> V) : List V -> List (List Bool) -> V
  | [], [] => Dv
  | [], _ :: _ => Dv
  | _ :: _, [] => Dv
  | D :: Ds, y :: ys => FmV.or (FmV.and D (F y)) (FmV.and (FmV.neg D) (selF Dv F Ds ys))

/-- **The selected value is f of the selected point.** -/
theorem sel_val (e : Sum Nat Nat -> Bool) (Dv : V) (F : List Bool -> V) (f : List Bool -> Bool) (d : List Bool)
    (hd : evV e Dv = f d) :
    forall (Ds : List V) (ys : List (List Bool)), (forall y, List.Mem y ys -> evV e (F y) = f y) ->
    evV e (selF Dv F Ds ys) = f (Found.Pnp2768.firstB d (mapL (evV e) Ds) ys)
  | [], [], _ => hd
  | [], _ :: _, _ => hd
  | _ :: _, [], _ => hd
  | D :: Ds, y :: ys, hy => by
    show (evV e D && evV e (F y) || (!(evV e D)) && evV e (selF Dv F Ds ys)) =
      f (cond (evV e D) y (Found.Pnp2768.firstB d (mapL (evV e) Ds) ys))
    rw [sel_val e Dv F f d hd Ds ys (fun z hz => hy z (.tail _ hz)), hy y (.head _)]
    cases evV e D with
    | true =>
      show (true && f y || (!true) && f (Found.Pnp2768.firstB d (mapL (evV e) Ds) ys)) = f y
      cases f y <;> rfl
    | false => rfl

/-- **The selected value is f of the firstF point.** -/
theorem sel_first (e : Sum Nat Nat -> Bool) (Dv : V) (F : List Bool -> V) (f : List Bool -> Bool) (k : Nat) (d : List Bool)
    (hdk : d.length = k) (hd : evV e Dv = f d) (Ds : List V) (ys : List (List Bool))
    (hk : forall y, List.Mem y ys -> y.length = k) (hy : forall y, List.Mem y ys -> evV e (F y) = f y) :
    evV e (selF Dv F Ds ys) = f (mapL (evV e) (Found.Pnp2768.firstF d Ds ys)) := by
  rw [Found.Pnp2768.ev_firstF e k d hdk Ds ys hk]
  exact sel_val e Dv F f d hd Ds ys hy

/-- The value formula of the fill point. -/
def fillHV (n L base : Nat) (C0 : Circ) (EQ : List V) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) : V :=
  selF (Found.Pnp2781.tbF base d) (Found.Pnp2781.tbF base)
    (Found.Pnp2764.rdF (Found.Pnp2775.scanG (Found.Pnp2781.tbF base) (Found.Pnp2765.srC n L EQ Ch o L [] C0).2 Ce oe pts
      (Found.Pnp2765.srC n L EQ Ch o L [] C0).1).2) pts

/-- **The value bit of the fill point.** -/
theorem fillHV_val (x : Nat -> Bool) (n L base : Nat) (f : List Bool -> Bool) (C0 : Circ) (EQ : List V)
    (pts : List (List Bool)) (d : List Bool) (hd : d.length = n + 1) (hk : forall y, List.Mem y pts -> y.length = n + 1)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    evV (rdV x (evalC x (Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1))
        (fillHV n L base C0 EQ pts d Ch o Ce oe) =
      f (mapL (evV (rdV x (evalC x (Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1)))
        (Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2) :=
  sel_first (rdV x (evalC x (Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1))
    (Found.Pnp2781.tbF base d) (Found.Pnp2781.tbF base) f (n + 1) d hd (hx d hd) _ pts hk (fun y hy => hx y (hk y hy))

end Found.Pnp2787

#print axioms Found.Pnp2787.sel_val
#print axioms Found.Pnp2787.sel_first
#print axioms Found.Pnp2787.fillHV_val
