/-
  T330 piece 1985. found/Pnp1985 -- the honest witness string agrees with the y copy (route (a)-2,
  concrete checker H10 step (iv), PNP_MAP note 91 progress 669): the honest witness string of a goal
  block holds, below the item list start Q0, the bits of string k of the y copy xsY (read as yB, false
  past its end), then the item fields Fs from Q0 and the goal item fields FG from QG >= Q0. When string
  k of xsY has a bit at every position below Y and Y <= Q0, Y <= N, the placed string agrees with the y
  copy below Y (hon_agb): this is the hypothesis hA (AgB, Pnp1880) of the checker step.

  ob, yB, hon_agb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1898
import found.Pnp1880
import found.Pnp1899

namespace Found.Pnp1985

set_option autoImplicit false

open Found.Pnp774 (strAt)
open Found.Pnp1865 (setS)
open Found.Pnp1898 (fnL)
open Found.Pnp1653 (AllW putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1880 (AgB)

/-- The bit of an optional bit, false when absent. -/
def ob : Option Bool -> Bool
  | some b => b
  | none => false

/-- String k of a list as a bit function (false past its end). -/
def yB (xsY : List (List Bool)) (k : Nat) (p : Nat) : Bool := ob (strAt xsY k p)

theorem hon_agb (xs1 xsY : List (List Bool)) (k Y Q0 QG N W : Nat) (Fs FG : List (List Bool))
    (hk : k < xs1.length) (hY : forall p, p < Y -> Exists fun b => strAt xsY k p = some b)
    (hYQ : Y <= Q0) (hQG : Q0 <= QG) (hYN : Y <= N) (hw : AllW W Fs) (hwG : AllW W FG) :
    AgB (setS xs1 k (fnL (putAll [] (putFs Q0 W Fs (putFs QG W FG (yB xsY k)))) N)) xsY k Y := by
  intro p hp
  rw [Found.Pnp1898.str_place xs1 k N _ hk p (Nat.lt_of_lt_of_le hp hYN)]
  have hq : p < Q0 := Nat.lt_of_lt_of_le hp hYQ
  show some (putFs Q0 W Fs (putFs QG W FG (yB xsY k)) p) = strAt xsY k p
  rw [Found.Pnp1653.putFs_out W _ Fs Q0 p hw (Or.inl hq),
    Found.Pnp1653.putFs_out W _ FG QG p hwG (Or.inl (Nat.lt_of_lt_of_le hq hQG))]
  obtain ⟨b, hb⟩ := hY p hp
  show some (ob (strAt xsY k p)) = strAt xsY k p
  rw [hb]
  rfl

end Found.Pnp1985

#print axioms Found.Pnp1985.hon_agb
