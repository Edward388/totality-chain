/-
  T330 piece 2711. found/Pnp2711 -- H67 path (i), piece K6f-15a: constant wires for a candidate point.
  The threshold gadget of Pnp2705 reads the points ps ++ [y] from wires (hP). In a round the candidate y is a fixed
  string, so it is put on wires as constants: cstC y appends one constant wire per bit, evalC of C ++ cstC y is
  evalC C ++ y (eval_cst), and the wire list rngC K y = [K, K+1, ...] reads y back from any later value list
  (read_rng), with all wires below K + |y| (rng_lt).
    * cstC, acc_cst, eval_cst, rngC, len_rngC, rng_lt, read_rng.
  CIC dependence: none.
-/
import found.Pnp2710
namespace Found.Pnp2711
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2699 (ptF)

/-- One constant wire per bit. -/
def cstC : List Bool -> Circ
  | [] => []
  | b :: y => (FmV.cst b : V) :: cstC y

theorem acc_cst (x : Nat -> Bool) : forall (y : List Bool) (vs : List Bool), accC x vs (cstC y) = vs ++ y
  | [], vs => (Found.Owf125.app_nil' vs).symm
  | b :: y, vs => by
    show accC x (vs ++ [b]) (cstC y) = vs ++ b :: y
    rw [acc_cst x y (vs ++ [b]), Found.Owf140.app_assoc']
    rfl

theorem eval_cst (x : Nat -> Bool) (C : Circ) (y : List Bool) : evalC x (C ++ cstC y) = evalC x C ++ y := by
  rw [Found.Pnp679.evalC_app]
  exact acc_cst x y (evalC x C)

/-- The wires K, K+1, ... one per bit of y. -/
def rngC : Nat -> List Bool -> List Nat
  | _, [] => []
  | K, _ :: y => K :: rngC (K + 1) y

theorem len_rngC : forall (K : Nat) (y : List Bool), (rngC K y).length = y.length
  | _, [] => rfl
  | K, _ :: y => congrArg (· + 1) (len_rngC (K + 1) y)

theorem rng_lt : forall (K : Nat) (y : List Bool) (w : Nat), List.Mem w (rngC K y) -> w < K + y.length
  | _, [], _, h => nomatch h
  | K, _ :: y, w, h => by
    cases h with
    | head => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.succ_le_succ (Nat.le_add_right K _))
    | tail _ h' =>
      have e : K + 1 + y.length = K + (y.length + 1) := by rw [Nat.add_assoc, Nat.add_comm 1]
      have := rng_lt (K + 1) y w h'
      rw [e] at this
      exact this

/-- **The wires rngC K y read y.** -/
theorem read_rng (x : Nat -> Bool) : forall (y : List Bool) (vs rest : List Bool),
    mapL (evV (rdV x (vs ++ (y ++ rest)))) (ptF (rngC vs.length y)) = y
  | [], _, _ => rfl
  | b :: y, vs, rest => by
    show evV (rdV x (vs ++ (b :: (y ++ rest)))) (FmV.var (.inr vs.length)) ::
      mapL (evV (rdV x (vs ++ (b :: (y ++ rest))))) (ptF (rngC (vs.length + 1) y)) = b :: y
    have e1 : evV (rdV x (vs ++ (b :: (y ++ rest)))) (FmV.var (.inr vs.length) : V) = b :=
      Found.Pnp2317.rdW_app_len vs (b :: (y ++ rest)) 0
    have e2 : vs ++ (b :: (y ++ rest)) = (vs ++ [b]) ++ (y ++ rest) := (Found.Owf140.app_assoc' vs [b] (y ++ rest)).symm
    have e3 : (vs ++ [b]).length = vs.length + 1 := Found.Pnp2621.len_app' vs [b]
    rw [e1, e2, <- e3, read_rng x y (vs ++ [b]) rest]

end Found.Pnp2711

#print axioms Found.Pnp2711.acc_cst
#print axioms Found.Pnp2711.eval_cst
#print axioms Found.Pnp2711.len_rngC
#print axioms Found.Pnp2711.rng_lt
#print axioms Found.Pnp2711.read_rng
