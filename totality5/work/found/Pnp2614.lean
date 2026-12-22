/-
  T330 piece 2614. found/Pnp2614 -- W53s attack (b), step b1: the XOR of period-2 gates is one parity.
  A gate whose value has period 2 is g.2 0 on even sums and g.2 1 on odd ones (per2_val). So the XOR of a list of such
  gates is a constant k0 XOR the parity of one linear form whose coefficients are the sum of the coefficients of the
  non-constant gates (xorG_par). With Pnp2606.cnt_par the count of the gates is even exactly when that parity
  equals the constant (ev_cnt2). This is the first step of the case where every bottom gate of a depth-2 MOD_6
  circuit is a MOD_2 gate: the mod-2 part of the top is a single affine parity.
    * ev_add, per2_val, act, aS, k0, gval2, lsum_cond, xorG_par, ev_cnt2.
  CIC dependence: none.
-/
import found.Pnp2612
namespace Found.Pnp2614
set_option autoImplicit false
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval xorG)
open Found.Pnp2589 (cnt)
open Found.Pnp2595 (ev)
open Found.Pnp2602 (ev_succ)

theorem ev_add (u : Nat) : forall w, ev (u + w) = !(xor (ev u) (ev w))
  | 0 => by show ev u = !(xor (ev u) true); cases ev u <;> rfl
  | w + 1 => by
    show ev (u + w + 1) = !(xor (ev u) (ev (w + 1)))
    rw [ev_succ, ev_succ, ev_add u w]; cases ev u <;> cases ev w <;> rfl

theorem per2_val (f : Nat -> Bool) (h : forall v, f (v + 2) = f v) : forall v, f v = cond (ev v) (f 0) (f 1)
  | 0 => rfl
  | 1 => rfl
  | v + 2 => by rw [h v, per2_val f h v]; rfl

/-- The gate is not constant on the parity of its sum. -/
def act (g : Gate) : Bool := xor (g.2 0) (g.2 1)

/-- The summed coefficients of the non-constant gates. -/
def aS : List Gate -> Nat -> Nat
  | [], _ => 0
  | g :: gs, j => cond (act g) (g.1 j) 0 + aS gs j

def k0 : List Gate -> Bool
  | [] => false
  | g :: gs => xor (g.2 0) (k0 gs)

theorem gval2 (n : Nat) (g : Gate) (hg : forall v, g.2 (v + 2) = g.2 v) (x : Nat -> Bool) :
    gval n g x = xor (g.2 0) (act g && !(ev (lsum g.1 x n))) := by
  show g.2 (lsum g.1 x n) = _
  rw [per2_val g.2 hg]
  unfold act
  cases ev (lsum g.1 x n) <;> cases g.2 0 <;> cases g.2 1 <;> rfl

theorem lsum_cond (b : Bool) (a : Nat -> Nat) (x : Nat -> Bool) (n : Nat) :
    lsum (fun j => cond b (a j) 0) x n = cond b (lsum a x n) 0 := by
  cases b with
  | true => rfl
  | false => exact Found.Pnp2604.lsum_zero _ x n (fun _ _ => rfl)

/-- **The XOR of period-2 gates is a constant XOR one parity.** -/
theorem xorG_par (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v) ->
    xorG n gs x = xor (k0 gs) (!(ev (lsum (aS gs) x n)))
  | [], _ => by
    show false = xor false (!(ev (lsum (aS []) x n)))
    rw [Found.Pnp2604.lsum_zero (aS []) x n (fun _ _ => rfl)]; rfl
  | g :: gs, h => by
    show xor (gval n g x) (xorG n gs x) = xor (xor (g.2 0) (k0 gs)) (!(ev (lsum (fun j => cond (act g) (g.1 j) 0 + aS gs j) x n)))
    rw [gval2 n g (h g (List.Mem.head _)) x, xorG_par n x gs (fun g' h' => h g' (List.Mem.tail _ h')),
      Found.Pnp2604.lsum_add, lsum_cond, ev_add]
    cases act g with
    | false =>
      show xor (xor (g.2 0) false) (xor (k0 gs) (!(ev (lsum (aS gs) x n)))) =
        xor (xor (g.2 0) (k0 gs)) (!(!(xor (ev 0) (ev (lsum (aS gs) x n)))))
      cases g.2 0 <;> cases k0 gs <;> cases ev (lsum (aS gs) x n) <;> rfl
    | true =>
      show xor (xor (g.2 0) (true && !(ev (lsum g.1 x n)))) (xor (k0 gs) (!(ev (lsum (aS gs) x n)))) =
        xor (xor (g.2 0) (k0 gs)) (!(!(xor (ev (lsum g.1 x n)) (ev (lsum (aS gs) x n)))))
      cases g.2 0 <;> cases k0 gs <;> cases ev (lsum g.1 x n) <;> cases ev (lsum (aS gs) x n) <;> rfl

/-- **The count of period-2 gates is even exactly when the parity matches the constant.** -/
theorem ev_cnt2 (n : Nat) (x : Nat -> Bool) (gs : List Gate) (h : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v) :
    ev (cnt n x gs) = !(xor (k0 gs) (!(ev (lsum (aS gs) x n)))) := by
  rw [Found.Pnp2606.cnt_par, xorG_par n x gs h]

end Found.Pnp2614

#print axioms Found.Pnp2614.ev_add
#print axioms Found.Pnp2614.per2_val
#print axioms Found.Pnp2614.gval2
#print axioms Found.Pnp2614.lsum_cond
#print axioms Found.Pnp2614.xorG_par
#print axioms Found.Pnp2614.ev_cnt2
