/-
  T330 piece 2242. found/Pnp2242 -- bit fields for the indexed tableau (gap reduction, window 5 side).

  A tableau variable v = (t, (j, b)) has the address addr v = bits(t) ++ bits(j) ++ bits(b) (LSB first,
  LT + LW + LK bits); dec reads the three fields back (dec_addr, when each field is below its power of two;
  valB_bits). The clause family of Pnp2241 reads the table at pk L a = genL L (nthB a), the address in
  reverse order; rv undoes it (rv_pk). So the honest table tbOf s z = s (dec (rv z)) returns s v at the
  address of every v in range (tbOf_ok): a computed table, no search and no choice.
    * valB_bits, tkL, drL, tk_app, dr_app, rv, len_app', snoc_ex, genL_congr, rv_pk, addr, len_addr, dec,
      dec_addr, pk, tbOf, tbOf_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2241
import found.Pnp231
import found.Owf99

namespace Found.Pnp2242

set_option autoImplicit false

open Found.Owf2 (bv)
open Found.Owf99 (valB)
open Found.Pnp231 (half half_spec bitsOf len_bitsOf half_lt)
open Found.Pnp9 (V)
open Found.Pnp2217 (nthB)
open Found.Pnp2222 (nth_app_l nth_app_r)
open Found.Pnp2241 (genL)

theorem valB_bits : forall (k n : Nat), n < 2 ^ k -> valB (bitsOf k n) = n
  | 0, n, h => by
    cases n with
    | zero => rfl
    | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)
  | k + 1, n, h => by
    show bv (half n).2 + 2 * valB (bitsOf k (half n).1) = n
    rw [valB_bits k _ (half_lt k n h), Nat.add_comm]
    exact half_spec n

def tkL : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: l => b :: tkL n l

def drL : Nat -> List Bool -> List Bool
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => drL n l

theorem tk_app (w : List Bool) : forall u : List Bool, tkL u.length (u ++ w) = u
  | [] => rfl
  | b :: u => congrArg (List.cons b) (tk_app w u)

theorem dr_app (w : List Bool) : forall u : List Bool, drL u.length (u ++ w) = w
  | [] => rfl
  | _ :: u => dr_app w u

def rv : List Bool -> List Bool
  | [] => []
  | x :: l => rv l ++ [x]

theorem len_app' (B : List Bool) : forall A : List Bool, (A ++ B).length = A.length + B.length
  | [] => (Nat.zero_add _).symm
  | _ :: A => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app' B A, Nat.add_right_comm]

theorem snoc_ex : forall (n : Nat) (a : List Bool), a.length = n + 1 ->
    Exists fun a' : List Bool => Exists fun x : Bool => a = a' ++ [x] /\ a'.length = n
  | _, [], h => Nat.noConfusion h
  | 0, x :: [], _ => Exists.intro [] (Exists.intro x (And.intro rfl rfl))
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | n + 1, y :: a, h => by
    have ⟨a', x, e, hl⟩ := snoc_ex n a (Nat.succ.inj h)
    exact Exists.intro (y :: a') (Exists.intro x (And.intro (by rw [e]; rfl) (congrArg Nat.succ hl)))

theorem genL_congr {α : Type} : forall (n : Nat) (f g : Nat -> α), (forall j, j < n -> f j = g j) -> genL n f = genL n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show f n :: genL n f = g n :: genL n g
    rw [h n (Nat.lt_succ_self n), genL_congr n f g (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]

theorem rv_pk : forall (n : Nat) (a : List Bool), a.length = n -> rv (genL n (fun j => nthB a j)) = a
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | n + 1, a, h => by
    have ⟨a', x, e, hl⟩ := snoc_ex n a h
    rw [e]
    show rv (nthB (a' ++ [x]) n :: genL n (fun j => nthB (a' ++ [x]) j)) = a' ++ [x]
    have e1 : nthB (a' ++ [x]) n = x := by
      have r := nth_app_r [x] 0 a'
      rw [Nat.add_zero, hl] at r
      exact r
    have e2 : genL n (fun j => nthB (a' ++ [x]) j) = genL n (fun j => nthB a' j) :=
      genL_congr n _ _ (fun j hj => nth_app_l [x] a' j (by rw [hl]; exact hj))
    rw [e1, e2]
    show rv (genL n (fun j => nthB a' j)) ++ [x] = a' ++ [x]
    rw [rv_pk n a' hl]

/-- The address of a tableau variable. -/
def addr (LT LW LK : Nat) (v : V) : List Bool := bitsOf LT v.1 ++ (bitsOf LW v.2.1 ++ bitsOf LK v.2.2)

theorem len_addr (LT LW LK : Nat) (v : V) : (addr LT LW LK v).length = LT + (LW + LK) := by
  show (bitsOf LT v.1 ++ (bitsOf LW v.2.1 ++ bitsOf LK v.2.2)).length = _
  rw [len_app', len_app', len_bitsOf, len_bitsOf, len_bitsOf]

/-- Read the three fields back. -/
def dec (LT LW : Nat) (a : List Bool) : V :=
  (valB (tkL LT a), (valB (tkL LW (drL LT a)), valB (drL LW (drL LT a))))

theorem dec_addr (LT LW LK : Nat) (v : V) (ht : v.1 < 2 ^ LT) (hj : v.2.1 < 2 ^ LW) (hb : v.2.2 < 2 ^ LK) :
    dec LT LW (addr LT LW LK v) = v := by
  have d1 := dr_app (bitsOf LW v.2.1 ++ bitsOf LK v.2.2) (bitsOf LT v.1)
  have t1 := tk_app (bitsOf LW v.2.1 ++ bitsOf LK v.2.2) (bitsOf LT v.1)
  have d2 := dr_app (bitsOf LK v.2.2) (bitsOf LW v.2.1)
  have t2 := tk_app (bitsOf LK v.2.2) (bitsOf LW v.2.1)
  rw [len_bitsOf] at d1 t1 d2 t2
  show (valB (tkL LT (addr LT LW LK v)), (valB (tkL LW (drL LT (addr LT LW LK v))),
    valB (drL LW (drL LT (addr LT LW LK v))))) = v
  have ea : addr LT LW LK v = bitsOf LT v.1 ++ (bitsOf LW v.2.1 ++ bitsOf LK v.2.2) := rfl
  rw [ea, t1, d1, t2, d2, valB_bits LT _ ht, valB_bits LW _ hj, valB_bits LK _ hb]

/-- The table argument of an address. -/
def pk (L : Nat) (a : List Bool) : List Bool := genL L (fun j => nthB a j)

/-- The honest table of an assignment. -/
def tbOf (LT LW : Nat) (s : V -> Bool) (z : List Bool) : Bool := s (dec LT LW (rv z))

theorem tbOf_ok (LT LW LK : Nat) (s : V -> Bool) (v : V) (ht : v.1 < 2 ^ LT) (hj : v.2.1 < 2 ^ LW) (hb : v.2.2 < 2 ^ LK) :
    tbOf LT LW s (pk (LT + (LW + LK)) (addr LT LW LK v)) = s v := by
  show s (dec LT LW (rv (genL (LT + (LW + LK)) (fun j => nthB (addr LT LW LK v) j)))) = s v
  rw [rv_pk _ _ (len_addr LT LW LK v), dec_addr LT LW LK v ht hj hb]

end Found.Pnp2242

#print axioms Found.Pnp2242.valB_bits
#print axioms Found.Pnp2242.tkL
#print axioms Found.Pnp2242.drL
#print axioms Found.Pnp2242.tk_app
#print axioms Found.Pnp2242.dr_app
#print axioms Found.Pnp2242.rv
#print axioms Found.Pnp2242.len_app'
#print axioms Found.Pnp2242.snoc_ex
#print axioms Found.Pnp2242.genL_congr
#print axioms Found.Pnp2242.rv_pk
#print axioms Found.Pnp2242.addr
#print axioms Found.Pnp2242.len_addr
#print axioms Found.Pnp2242.dec
#print axioms Found.Pnp2242.dec_addr
#print axioms Found.Pnp2242.pk
#print axioms Found.Pnp2242.tbOf
#print axioms Found.Pnp2242.tbOf_ok
