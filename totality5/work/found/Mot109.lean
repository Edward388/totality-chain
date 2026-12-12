/-
  T333 piece Mot109. found/Mot109 -- the Kunneth axiom on Betti numbers and its consistency with
  Poincare duality on a product (definition ladder toward the statement of the standard conjectures).

  The Kunneth formula H^k(X x Y) = sum over i + j = k of H^i(X) (x) H^j(Y) gives on dimensions the
  antidiagonal convolution kd a b k = sum over i + j = k of a i * b j, written by structural
  recursion on k (kd a b (k+1) = a 0 * b (k+1) + kd (a o succ) b k), so no subtraction is used.
  KunnethAx W says that the Betti numbers of the Segre product prodV X Y are the convolution of
  those of X and Y. If a vanishes above p and b above q, the convolution vanishes above p + q
  (kd_above) and equals a p * b q in degree p + q (kd_top). Hence, under Poincare duality for X of
  dimension d and Y of dimension e (Mot107.PoincareAx), the Kunneth axiom gives the product
  H^(2d+2e)(X x Y) of dimension 1 (kun_top) and H^k(X x Y) = 0 above 2d + 2e (kun_above): the
  Betti numbers that Poincare duality requires for X x Y of dimension d + e.
    * kd, KunnethAx;
    * zero_add', zero_mul', kd_zero, kd_above, kd_top, kun_top, kun_above.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot107

namespace Found.Mot109

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot4 (Dim)
open Found.Mot7 (prodV)
open Found.Mot107 (WeilData PoincareAx)

/-- The antidiagonal convolution: kd a b k = sum over i + j = k of a i * b j. -/
def kd (a b : Nat -> Nat) : Nat -> Nat
  | 0 => a 0 * b 0
  | k + 1 => a 0 * b (k + 1) + kd (fun i => a (i + 1)) b k

theorem zero_add' : forall n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

theorem zero_mul' : forall n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => (zero_mul' n : 0 * n + 0 = 0)

/-- The convolution with an identically zero sequence vanishes. -/
theorem kd_zero (b : Nat -> Nat) : forall (k : Nat) (a : Nat -> Nat), (forall i, a i = 0) -> kd a b k = 0
  | 0, a, h => by
    show a 0 * b 0 = 0
    rw [h 0]; exact zero_mul' (b 0)
  | k + 1, a, h => by
    show a 0 * b (k + 1) + kd (fun i => a (i + 1)) b k = 0
    rw [h 0, zero_mul' (b (k + 1)), zero_add']
    exact kd_zero b k (fun i => a (i + 1)) (fun i => h (i + 1))

/-- If a vanishes above p and b above q, the convolution vanishes above p + q. -/
theorem kd_above (b : Nat -> Nat) (q : Nat) (hb : forall j, q < j -> b j = 0) :
    forall (p : Nat) (a : Nat -> Nat), (forall i, p < i -> a i = 0) ->
      forall k, q + p < k -> kd a b k = 0
  | _, _, _, 0, hk => False.elim (Nat.not_lt_zero _ hk)
  | 0, a, ha, k + 1, hk => by
    show a 0 * b (k + 1) + kd (fun i => a (i + 1)) b k = 0
    rw [hb (k + 1) hk]
    show 0 + kd (fun i => a (i + 1)) b k = 0
    rw [zero_add']
    exact kd_zero b k (fun i => a (i + 1)) (fun i => ha (i + 1) (Nat.succ_pos i))
  | p + 1, a, ha, k + 1, hk => by
    show a 0 * b (k + 1) + kd (fun i => a (i + 1)) b k = 0
    rw [hb (k + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right q (p + 1)) hk)]
    show 0 + kd (fun i => a (i + 1)) b k = 0
    rw [zero_add']
    exact kd_above b q hb p (fun i => a (i + 1)) (fun i hi => ha (i + 1) (Nat.succ_lt_succ hi)) k
      (Nat.lt_of_succ_lt_succ hk)

/-- If a vanishes above p and b above q, the convolution in degree p + q is a p * b q. -/
theorem kd_top (b : Nat -> Nat) (q : Nat) (hb : forall j, q < j -> b j = 0) :
    forall (p : Nat) (a : Nat -> Nat), (forall i, p < i -> a i = 0) -> kd a b (q + p) = a p * b q
  | 0, a, ha => by
    cases q with
    | zero => rfl
    | succ q' =>
      show a 0 * b (q' + 1) + kd (fun i => a (i + 1)) b q' = a 0 * b (q' + 1)
      rw [kd_zero b q' (fun i => a (i + 1)) (fun i => ha (i + 1) (Nat.succ_pos i))]
      rfl
  | p + 1, a, ha => by
    show a 0 * b (q + p + 1) + kd (fun i => a (i + 1)) b (q + p) = a (p + 1) * b q
    rw [hb (q + p + 1) (Nat.lt_succ_of_le (Nat.le_add_right q p))]
    show 0 + kd (fun i => a (i + 1)) b (q + p) = a (p + 1) * b q
    rw [zero_add']
    exact kd_top b q hb p (fun i => a (i + 1)) (fun i hi => ha (i + 1) (Nat.succ_lt_succ hi))

section
variable {R : Type} {F : Fld R} {S : Type}

/-- The Kunneth axiom on dimensions: the Betti numbers of X x Y are the convolution of those of
    X and Y. -/
def KunnethAx (W : WeilData F S) : Prop :=
  forall (X Y : PVar F.toCRing) (k : Nat), W.b (prodV F.toCRing X Y) k = kd (W.b X) (W.b Y) k

/-- Kunneth and Poincare duality for X (dimension d) and Y (dimension e): the top cohomology
    H^(2d+2e)(X x Y) is a line. -/
theorem kun_top (K : CRing S) (W : WeilData F S) (hP : PoincareAx K W) (hK : KunnethAx W)
    (X Y : PVar F.toCRing) (d e : Nat) (hX : Dim F X d) (hY : Dim F Y e) :
    W.b (prodV F.toCRing X Y) (2 * e + 2 * d) = 1 := by
  rw [hK X Y (2 * e + 2 * d),
    kd_top (W.b Y) (2 * e) (hP Y e hY).2.1 (2 * d) (W.b X) (hP X d hX).2.1,
    (hP X d hX).1, (hP Y e hY).1]

/-- Kunneth and Poincare duality for X (dimension d) and Y (dimension e): the cohomology of
    X x Y vanishes above degree 2d + 2e. -/
theorem kun_above (K : CRing S) (W : WeilData F S) (hP : PoincareAx K W) (hK : KunnethAx W)
    (X Y : PVar F.toCRing) (d e : Nat) (hX : Dim F X d) (hY : Dim F Y e) :
    forall k, 2 * e + 2 * d < k -> W.b (prodV F.toCRing X Y) k = 0 := fun k hk =>
  (hK X Y k).trans (kd_above (W.b Y) (2 * e) (hP Y e hY).2.1 (2 * d) (W.b X) (hP X d hX).2.1 k hk)

end

end Found.Mot109

#print axioms Found.Mot109.kd
#print axioms Found.Mot109.zero_add'
#print axioms Found.Mot109.zero_mul'
#print axioms Found.Mot109.kd_zero
#print axioms Found.Mot109.kd_above
#print axioms Found.Mot109.kd_top
#print axioms Found.Mot109.KunnethAx
#print axioms Found.Mot109.kun_top
#print axioms Found.Mot109.kun_above
