/-
  T330 piece 1372. found/Pnp1372 -- equal or plus one, chosen by a bit (route (a)-2, step (viii),
  PNP_MAP note 91 progress 65, part (iii)): the segment of the last toucher of a segment is the same
  segment or the one before, so the high part of its window start is equal to the high part hi of lo
  or one less, and the top bit of the skip field says which. selB d l m is eqB l m when d is false and
  incB l m when d is true. SelAt q o c a b Y Nn pops the bit d from c and runs EqBAt (Pnp1353) or
  IncAt (Pnp1371). sel_run: it ends at Y when selB holds and at Nn otherwise (also when c is empty),
  within 2 |a| + 3 steps, with a and b empty when it accepts, c holding what is left after the bit,
  and every other register kept).

  selB, bitN, SelAt; selB_sound, sel_run.
    * selB, SelAt; selB_sound, sel_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1371

namespace Found.Pnp1372

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp70 (bsel)
open Found.Pnp1353 (eqB eqB_sound EqBAt eqb_run)
open Found.Pnp1371 (incB incB_sound IncAt inc_run)

/-- Equal (bit false) or plus one (bit true). -/
def selB : Bool -> List Bool -> List Bool -> Bool
  | false, l, m => eqB l m
  | true, l, m => incB l m

/-- A bit as a number. -/
def bitN : Bool -> Nat
  | false => 0
  | true => 1

theorem selB_sound (d : Bool) (l m : List Bool) (h : selB d l m = true) :
    binV m = binV l + bitN d /\ m.length = l.length := by
  cases d with
  | false => have e := eqB_sound l m h; rw [e]; exact ⟨rfl, rfl⟩
  | true => exact incB_sound l m h

structure SelAt (q : List IIns) (o c a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Nn (o + 1) (o + 5)))
  eq : EqBAt q (o + 1) a b Y Nn
  inc : IncAt q (o + 5) a b Y Nn

/-- Equal or plus one, chosen by the bit on top of c. -/
theorem sel_run (xs : List (List Bool)) (q : List IIns) (o c a b Y Nn : Nat) (he : SelAt q o c a b Y Nn)
    (hab : Nat.beq a b = false) (hca : Nat.beq c a = false) (hcb : Nat.beq c b = false)
    (d : Bool) (lc la lb : List Bool) (x : Nat -> List Bool) (hc : x c = d :: lc) (ha : x a = la) (hb : x b = lb) :
    Exists fun N => Exists fun y => N <= 2 * la.length + 3 /\ IRuns xs q N o x (bsel (selB d la lb) Y Nn) y /\
      (selB d la lb = true -> y a = [] /\ y b = []) /\ y c = lc /\
      forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i c = false -> y i = x i := by
  let x1 := upd x c lc
  have x1a : x1 a = la := by show upd x c lc a = la; rw [upd_other x c a lc (hcd' a c hca)]; exact ha
  have x1b : x1 b = lb := by show upd x c lc b = lb; rw [upd_other x c b lc (hcd' b c hcb)]; exact hb
  have x1c : x1 c = lc := upd_same x c lc
  have k1 : forall i, Nat.beq i c = false -> x1 i = x i := fun i hi => upd_other x c i lc hi
  have e3 : forall N, N <= 2 * la.length + 2 -> 1 + N <= 2 * la.length + 3 := fun N h => by
    have t := Nat.add_le_add_left h 1
    have e : 1 + (2 * la.length + 2) = 2 * la.length + 3 := by lib_nat
    rw [e] at t; exact t
  cases d with
  | false =>
    have s0 : IRuns xs q 1 o x (o + 1) x1 := irun1_pop_cons xs q o c Nn (o + 1) (o + 5) he.i0 x false lc hc
    obtain ⟨N, y, bN, R, ok, yk⟩ := eqb_run xs q (o + 1) a b Y Nn he.eq hab la lb x1 x1a x1b
    exact ⟨1 + N, y, e3 N bN, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ok, by rw [yk c hca hcb]; exact x1c,
      fun i h1 h2 h3 => by rw [yk i h1 h2]; exact k1 i h3⟩
  | true =>
    have s0 : IRuns xs q 1 o x (o + 5) x1 := irun1_pop_cons xs q o c Nn (o + 1) (o + 5) he.i0 x true lc hc
    obtain ⟨N, y, bN, R, ok, yk⟩ := inc_run xs q (o + 5) a b Y Nn he.inc hab la lb x1 x1a x1b
    exact ⟨1 + N, y, e3 N bN, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ok, by rw [yk c hca hcb]; exact x1c,
      fun i h1 h2 h3 => by rw [yk i h1 h2]; exact k1 i h3⟩

end Found.Pnp1372

#print axioms Found.Pnp1372.selB_sound
#print axioms Found.Pnp1372.sel_run
