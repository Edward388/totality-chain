/-
  T330 piece 2579. found/Pnp2579 -- W53 attack (d), step D5d: a MOD_2 of MOD_3 gates computing AND, over F_4.
  A gate g = (a, F) has value F (sum of a_j x_j over j < n), F of period 3. A circuit c, gs has value
  c xor (XOR of its gates). If it computes AND_n (LibAccDagAnd.andB) at every point, then for every z in F_4^n
  the product of the z_j equals a sum of 3 |gs| + 1 terms d prod_j (1 + beta_j z_j) (ext_id). The terms are read
  from the gates (allD), and beta_j is 0 or w^{a_j} + 1 or w^{2 a_j} + 1.
    * Gate, gval, xorG, Ds, tval, sumD, b1, dbl, descs, allD, sumZ, prod_one, idL1, idL2, lsum_dbl, bit_xor,
      bit_and, add_r3, gate_id, xorG_id, circ_id, and_id, ext_sumD, ext_id, len_allD.
  CIC dependence: none.
-/
import found.Pnp2578
import lib.acc.AccDagAnd
namespace Found.Pnp2579
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero bit prodF prod_congr wp)
open Found.Pnp2577 (ext fac mixF ext_add ext_mul ext_prod ext_congr blt_lt)
open Found.Pnp2578 (lsum ip interp wp_lsum c0 c1 c2)

abbrev Gate := (Nat -> Nat) × (Nat -> Bool)

def gval (n : Nat) (g : Gate) (x : Nat -> Bool) : Bool := g.2 (lsum g.1 x n)

def xorG (n : Nat) : List Gate -> (Nat -> Bool) -> Bool
  | [], _ => false
  | g :: gs, x => xor (gval n g x) (xorG n gs x)

abbrev Ds := F4 × (Nat -> F4)

def tval (n : Nat) (d : Ds) (x : Nat -> Bool) : F4 := mul d.1 (prodF (fac (fun _ => one) d.2 x) n)

def sumD (n : Nat) : List Ds -> (Nat -> Bool) -> F4
  | [], _ => zero
  | d :: ds, x => add (tval n d x) (sumD n ds x)

def b1 (a : Nat -> Nat) (j : Nat) : F4 := add (wp (a j)) one
def dbl (a : Nat -> Nat) (j : Nat) : Nat := a j + a j

def descs : List Gate -> List Ds
  | [] => []
  | g :: gs => (c0 (g.2 0) (g.2 1) (g.2 2), fun _ => zero) :: (c1 (g.2 0) (g.2 1) (g.2 2), b1 g.1) ::
      (c2 (g.2 0) (g.2 1) (g.2 2), b1 (dbl g.1)) :: descs gs

def allD (c : Bool) (gs : List Gate) : List Ds := (bit c, fun _ => zero) :: descs gs

def sumZ (n : Nat) : List Ds -> (Nat -> F4) -> F4
  | [], _ => zero
  | d :: ds, z => add (mul d.1 (prodF (fun j => add one (mul (d.2 j) (z j))) n)) (sumZ n ds z)

theorem prod_one (x : Nat -> Bool) : forall n : Nat, prodF (fac (fun _ => one) (fun _ => zero) x) n = one
  | 0 => rfl
  | n + 1 => by
    show mul (prodF (fac (fun _ => one) (fun _ => zero) x) n) (add one (mul zero (bit (x n)))) = one
    rw [prod_one x n, Found.Pnp2576.zero_mul, Found.Pnp2576.add_zero, Found.Pnp2576.mul_one]

theorem idL1 (L a : Nat) : (L + L) + (a + a) = (L + a) + (L + a) := by lib_nat
theorem idL2 (L : Nat) : (L + L) + 0 = (L + 0) + (L + 0) := by lib_nat

theorem lsum_dbl (a : Nat -> Nat) (x : Nat -> Bool) : forall n : Nat, lsum (dbl a) x n = lsum a x n + lsum a x n
  | 0 => rfl
  | n + 1 => by
    show lsum (dbl a) x n + cond (x n) (a n + a n) 0 = (lsum a x n + cond (x n) (a n) 0) + (lsum a x n + cond (x n) (a n) 0)
    rw [lsum_dbl a x n]
    cases x n with
    | true => exact idL1 _ _
    | false => exact idL2 _

theorem bit_xor (a b : Bool) : bit (xor a b) = add (bit a) (bit b) := by cases a <;> cases b <;> rfl
theorem bit_and (a b : Bool) : bit (a && b) = mul (bit a) (bit b) := by cases a <;> cases b <;> rfl

theorem add_r3 (a b c S : F4) : add (add a (add b c)) S = add a (add b (add c S)) := by
  rw [Found.Pnp2576.add_assoc, Found.Pnp2576.add_assoc]

theorem gate_id (n : Nat) (g : Gate) (hp : forall v, g.2 (v + 3) = g.2 v) (x : Nat -> Bool) :
    bit (gval n g x) = add (tval n (c0 (g.2 0) (g.2 1) (g.2 2), fun _ => zero) x)
      (add (tval n (c1 (g.2 0) (g.2 1) (g.2 2), b1 g.1) x) (tval n (c2 (g.2 0) (g.2 1) (g.2 2), b1 (dbl g.1)) x)) := by
  show bit (g.2 (lsum g.1 x n)) = add (mul _ (prodF (fac (fun _ => one) (fun _ => zero) x) n))
    (add (mul _ (prodF (fac (fun _ => one) (b1 g.1) x) n)) (mul _ (prodF (fac (fun _ => one) (b1 (dbl g.1)) x) n)))
  rw [interp g.2 hp, prod_one, Found.Pnp2576.mul_one]
  have e1 : prodF (fac (fun _ => one) (b1 g.1) x) n = wp (lsum g.1 x n) := (wp_lsum g.1 x n).symm
  have e2 : prodF (fac (fun _ => one) (b1 (dbl g.1)) x) n = wp (lsum g.1 x n + lsum g.1 x n) := by
    rw [<- lsum_dbl]; exact (wp_lsum (dbl g.1) x n).symm
  rw [e1, e2]; rfl

theorem xorG_id (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v) ->
    bit (xorG n gs x) = sumD n (descs gs) x
  | [], _ => rfl
  | g :: gs, hp => by
    show bit (xor (gval n g x) (xorG n gs x)) = add (tval n _ x) (add (tval n _ x) (add (tval n _ x) (sumD n (descs gs) x)))
    rw [bit_xor, gate_id n g (hp g (List.Mem.head _)) x, xorG_id n x gs (fun g' h' => hp g' (List.Mem.tail _ h')), add_r3]

theorem circ_id (n : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (x : Nat -> Bool) : bit (xor c (xorG n gs x)) = sumD n (allD c gs) x := by
  show bit (xor c (xorG n gs x)) = add (mul (bit c) (prodF (fac (fun _ => one) (fun _ => zero) x) n)) (sumD n (descs gs) x)
  rw [bit_xor, xorG_id n x gs hp, prod_one, Found.Pnp2576.mul_one]

theorem and_id (x : Nat -> Bool) : forall n : Nat,
    bit (LibAccDagAnd.andB x n) = prodF (fac (fun _ => zero) (fun _ => one) x) n
  | 0 => rfl
  | n + 1 => by
    show bit (LibAccDagAnd.andB x n && x n) = mul (prodF (fac (fun _ => zero) (fun _ => one) x) n) (add zero (mul one (bit (x n))))
    rw [bit_and, and_id x n, Found.Pnp2576.one_mul, Found.Pnp2576.zero_add]

theorem ext_sumD (n : Nat) (z : Nat -> F4) (x : Nat -> Bool) : forall ds : List Ds, ext (sumD n ds) z n x = sumZ n ds z
  | [] => by
    show ext (fun _ => zero) z n x = zero
    have : forall k (y : Nat -> Bool), ext (fun _ => zero) z k y = zero := by
      intro k; induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        show add (mul (add one (z k)) (ext (fun _ => zero) z k _)) (mul (z k) (ext (fun _ => zero) z k _)) = zero
        rw [ih, ih, Found.Pnp2576.mul_zero, Found.Pnp2576.mul_zero]; rfl
    exact this n x
  | d :: ds => by
    rw [ext_congr (sumD n (d :: ds)) (fun y => add (mul d.1 (prodF (fac (fun _ => one) d.2 y) n)) (sumD n ds y)) z
      (fun _ => rfl) n x, ext_add, ext_mul, ext_prod (fun _ => one) d.2 z n n (Nat.le_refl n) x, ext_sumD n z x ds]
    show add (mul d.1 _) _ = add (mul d.1 _) _
    rw [prod_congr (mixF (fun _ => one) d.2 z n x) (fun j => add one (mul (d.2 j) (z j))) n (fun j hj => by
      show cond (Nat.blt j n) _ _ = _
      rw [blt_lt j n hj]; rfl)]

/-- **A MOD_2 of MOD_3 gates computing AND gives a sparse F_4 identity.** -/
theorem ext_id (n : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hC : forall x, xor c (xorG n gs x) = LibAccDagAnd.andB x n) (z : Nat -> F4) :
    prodF z n = sumZ n (allD c gs) z := by
  have h1 := ext_congr (fun y => prodF (fac (fun _ => zero) (fun _ => one) y) n) (sumD n (allD c gs)) z (fun y => by
    rw [<- and_id y n, <- hC y, circ_id n c gs hp y]) n (fun _ => false)
  rw [ext_prod (fun _ => zero) (fun _ => one) z n n (Nat.le_refl n), ext_sumD] at h1
  rw [<- h1]
  exact prod_congr z _ n (fun j hj => by
    show z j = cond (Nat.blt j n) (add zero (mul one (z j))) _
    rw [blt_lt j n hj]
    show z j = add zero (mul one (z j))
    rw [Found.Pnp2576.one_mul, Found.Pnp2576.zero_add])

theorem len_descs : forall gs : List Gate, (descs gs).length = 3 * gs.length
  | [] => rfl
  | g :: gs => by
    show (descs gs).length + 1 + 1 + 1 = 3 * (gs.length + 1)
    rw [len_descs gs]; lib_nat

theorem len_allD (c : Bool) (gs : List Gate) : (allD c gs).length = 3 * gs.length + 1 := by
  show (descs gs).length + 1 = _
  rw [len_descs]

end Found.Pnp2579

#print axioms Found.Pnp2579.prod_one
#print axioms Found.Pnp2579.idL1
#print axioms Found.Pnp2579.idL2
#print axioms Found.Pnp2579.lsum_dbl
#print axioms Found.Pnp2579.bit_xor
#print axioms Found.Pnp2579.bit_and
#print axioms Found.Pnp2579.add_r3
#print axioms Found.Pnp2579.gate_id
#print axioms Found.Pnp2579.xorG_id
#print axioms Found.Pnp2579.circ_id
#print axioms Found.Pnp2579.and_id
#print axioms Found.Pnp2579.ext_sumD
#print axioms Found.Pnp2579.ext_id
#print axioms Found.Pnp2579.len_descs
#print axioms Found.Pnp2579.len_allD
