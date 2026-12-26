/-
  T330 piece 2781. found/Pnp2781 -- H67 path (i), piece K6f-21e9: the fill point on top of the rounds.
  Put the fill circuit fillH of Pnp2777 on a circuit C0 whose point records W satisfy the record invariants of
  Pnp2779 (wires inside C0, value wires carry f) and read the points ps. The context formulas are QF of the records
  (Z_QV, rb_QV of Pnp2735) and the comparison bit of a point y reads the table at base + idx y from the input
  (tbF). If the input holds the table of f on the points of pts, the fill formulas evaluate to the fill point
  firstD f V0 d pts with V0 = toV L (srch (Pq n L f ps) L []) (fill_rounds), the point that good_setW1 of
  Pnp2758 adds to ps; by pref_V0 this V0 is a witness right on ps when one exists (fill_good).
    * tbF, firstD_congr, fill_rounds, fill_good.
  CIC dependence: none.
-/
import found.Pnp2779
namespace Found.Pnp2781
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB QF)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL)
open Found.Pnp2765 (srC)
open Found.Pnp2767 (ptE)
open Found.Pnp2777 (fillH)

/-- The comparison bit of a point: the table entry at base + idx y of the input. -/
def tbF (base : Nat) (y : List Bool) : V := FmV.var (.inl (base + Found.Pnp2694.idx y))

theorem firstD_congr (f f' : List Bool -> Bool) (V0 : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) :
    forall pts : List (List Bool), (forall y, List.Mem y pts -> f y = f' y) ->
    Found.Pnp2640.firstD f V0 d pts = Found.Pnp2640.firstD f' V0 d pts
  | [], _ => rfl
  | y :: ys, h => by
    show cond (Nat.beq (cond (Found.Pnp2600.votes y V0) 1 0) (cond (f y) 1 0)) (Found.Pnp2640.firstD f V0 d ys) y =
      cond (Nat.beq (cond (Found.Pnp2600.votes y V0) 1 0) (cond (f' y) 1 0)) (Found.Pnp2640.firstD f' V0 d ys) y
    rw [h y (.head _), firstD_congr f f' V0 d ys (fun z hz => h z (.tail _ hz))]

/-- **The fill point on top of the rounds.** -/
theorem fill_rounds (x : Nat -> Bool) (n L base : Nat) (f : List Bool -> Bool) (C0 : Circ) (W : List (Prod (List Nat) Nat))
    (ps : List (List Bool)) (hP : W.map (fun p => Found.Pnp2712.readW x (evalC x C0) p.1) = ps)
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C0.length) /\ p.2 < C0.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x C0) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C0) p.1))
    (pts : List (List Bool)) (d : List Bool) (hd : d.length = n + 1) (hk : forall y, List.Mem y pts -> y.length = n + 1)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (QF (W.map Found.Pnp2735.prV)).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y pts -> forall z : List Bool,
      z.length = (ptE y (srC n L (QF (W.map Found.Pnp2735.prV)) Ch o L [] C0).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z) :
    mapL (evV (rdV x (evalC x (fillH n L C0 (QF (W.map Found.Pnp2735.prV)) (tbF base) pts d Ch o Ce oe).1)))
        (fillH n L C0 (QF (W.map Found.Pnp2735.prV)) (tbF base) pts d Ch o Ce oe).2 =
      Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) d pts := by
  rw [Found.Pnp2777.fillH_val x n L C0 _ (Found.Pnp2735.rb_QV C0.length W hWK) (tbF base) (fun _ => True.intro) pts (n + 1) d hd hk
    Ch o Ce oe hCh hCe, Found.Pnp2779.ctx_val x f C0 W hv, hP]
  exact firstD_congr _ _ _ d pts (fun y hy => hx y (hk y hy))

/-- **The fill point is the one good_setW1 needs.** -/
theorem fill_good (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    List.Mem (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L []))
        (Found.Pnp2607.filt (Found.Pnp2607.rightAll f ps) (Found.Pnp2665.RW n L L)) \/
      Found.Pnp2607.filt (Found.Pnp2607.rightAll f ps) (Found.Pnp2665.RW n L L) = [] :=
  Found.Pnp2762.pref_V0 n L f ps

end Found.Pnp2781

#print axioms Found.Pnp2781.firstD_congr
#print axioms Found.Pnp2781.fill_rounds
#print axioms Found.Pnp2781.fill_good
