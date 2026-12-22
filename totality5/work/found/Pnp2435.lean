/-
  T330 piece 2435. found/Pnp2435 -- the table-composition language (chain step 5, item (iv)).

  Fam f t k is the k-fold composition of f : List Bool -> Bool on t-bit blocks: Fam 0 x = x 0 and Fam (k+1) x applies
  f to the values of Fam k on the t consecutive blocks of t^k bits. It reads only the first t^k bits (fam_congr).
  LF reads unC t ++ unC k ++ tab ++ xs with t >= 1, |tab| = 2^t and |xs| = t^k and answers Fam (tabF tab) t k on xs, where
  tabF tab looks the block up in the truth table tab (lf_val). Since tab is part of the input, one language carries
  every outer function, which is what the lower-bound side needs.
    * blk, valsN, Fam, binV, tabF, LF, vals_congr, blk_lt, fam_congr, beq_self, take_app, drop_app, lfB, lf_val.
  CIC dependence: none.
-/
import found.Pnp2434
import lib.Semi

namespace Found.Pnp2435

set_option autoImplicit false

def blk (x : Nat -> Bool) (s : Nat) : Nat -> Bool := fun j => x (s + j)

def valsN (F : (Nat -> Bool) -> Bool) (x : Nat -> Bool) (sz : Nat) : Nat -> List Bool
  | 0 => []
  | i + 1 => valsN F x sz i ++ [F (blk x (i * sz))]

def Fam (f : List Bool -> Bool) (t : Nat) : Nat -> (Nat -> Bool) -> Bool
  | 0, x => x 0
  | k + 1, x => f (valsN (Fam f t k) x (t ^ k) t)

def binV : List Bool -> Nat
  | [] => 0
  | false :: l => 2 * binV l
  | true :: l => 2 * binV l + 1

def tabF (tab : List Bool) (v : List Bool) : Bool := Found.Pnp191.asg tab (binV v)

def lfB (t k : Nat) (r2 : List Bool) : Bool :=
  match Nat.ble 1 t with
  | false => false
  | true => match Nat.beq r2.length (2 ^ t + t ^ k) with
    | true => Fam (tabF (r2.take (2 ^ t))) t k (Found.Pnp191.asg (r2.drop (2 ^ t)))
    | false => false

def LF (y : List Bool) : Bool :=
  lfB (Found.Pnp238.readUn y).1 (Found.Pnp238.readUn (Found.Pnp238.readUn y).2).1
    (Found.Pnp238.readUn (Found.Pnp238.readUn y).2).2

theorem vals_congr (F : (Nat -> Bool) -> Bool) (x y : Nat -> Bool) (sz : Nat) : forall i : Nat,
    (forall j, j < i -> F (blk x (j * sz)) = F (blk y (j * sz))) -> valsN F x sz i = valsN F y sz i
  | 0, _ => rfl
  | i + 1, h => by
    show valsN F x sz i ++ [F (blk x (i * sz))] = valsN F y sz i ++ [F (blk y (i * sz))]
    rw [vals_congr F x y sz i (fun j hj => h j (Nat.lt_succ_of_lt hj)), h i (Nat.lt_succ_self i)]

theorem blk_lt (t k j l : Nat) (hj : j < t) (hl : l < t ^ k) : j * t ^ k + l < t ^ (k + 1) := by
  refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) ?_
  rw [← Nat.succ_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right (t ^ k) hj) ?_
  rw [Nat.mul_comm]
  exact Nat.le_refl _

theorem fam_congr (f : List Bool -> Bool) (t : Nat) : forall (k : Nat) (x y : Nat -> Bool),
    (forall i, i < t ^ k -> x i = y i) -> Fam f t k x = Fam f t k y
  | 0, _, _, h => h 0 Nat.zero_lt_one
  | k + 1, x, y, h => by
    show f (valsN (Fam f t k) x (t ^ k) t) = f (valsN (Fam f t k) y (t ^ k) t)
    rw [vals_congr (Fam f t k) x y (t ^ k) t (fun j hj => fam_congr f t k _ _
      (fun l hl => h (j * t ^ k + l) (blk_lt t k j l hj hl)))]

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem take_app : forall (a b : List Bool), (a ++ b).take a.length = a
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons x) (take_app a b)

theorem drop_app : forall (a b : List Bool), (a ++ b).drop a.length = b
  | [], _ => rfl
  | _ :: a, b => drop_app a b

theorem lf_val (t k : Nat) (tab xs : List Bool) (h1 : 1 <= t) (ht : tab.length = 2 ^ t) (hx : xs.length = t ^ k) :
    LF (Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ (tab ++ xs))) = Fam (tabF tab) t k (Found.Pnp191.asg xs) := by
  show lfB (Found.Pnp238.readUn (Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ (tab ++ xs)))).1
    (Found.Pnp238.readUn (Found.Pnp238.readUn (Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ (tab ++ xs)))).2).1
    (Found.Pnp238.readUn (Found.Pnp238.readUn (Found.Pnp238.unC t ++ (Found.Pnp238.unC k ++ (tab ++ xs)))).2).2 = _
  rw [Found.Pnp238.read_un]
  show lfB t (Found.Pnp238.readUn (Found.Pnp238.unC k ++ (tab ++ xs))).1
    (Found.Pnp238.readUn (Found.Pnp238.unC k ++ (tab ++ xs))).2 = _
  rw [Found.Pnp238.read_un]
  show (match Nat.ble 1 t with
    | false => false
    | true => match Nat.beq (tab ++ xs).length (2 ^ t + t ^ k) with
        | true => Fam (tabF ((tab ++ xs).take (2 ^ t))) t k (Found.Pnp191.asg ((tab ++ xs).drop (2 ^ t)))
        | false => false) = _
  rw [Found.Pnp2404.le_ble 1 t h1]
  show (match Nat.beq (tab ++ xs).length (2 ^ t + t ^ k) with
        | true => Fam (tabF ((tab ++ xs).take (2 ^ t))) t k (Found.Pnp191.asg ((tab ++ xs).drop (2 ^ t)))
        | false => false) = _
  have e1 : (tab ++ xs).length = 2 ^ t + t ^ k := by rw [Found.Pnp2398.len_appG, ht, hx]
  rw [e1, beq_self]
  show Fam (tabF ((tab ++ xs).take (2 ^ t))) t k (Found.Pnp191.asg ((tab ++ xs).drop (2 ^ t))) = _
  have e2 : (tab ++ xs).take (2 ^ t) = tab := by rw [← ht]; exact take_app tab xs
  have e3 : (tab ++ xs).drop (2 ^ t) = xs := by rw [← ht]; exact drop_app tab xs
  rw [e2, e3]

end Found.Pnp2435

#print axioms Found.Pnp2435.vals_congr
#print axioms Found.Pnp2435.blk_lt
#print axioms Found.Pnp2435.fam_congr
#print axioms Found.Pnp2435.beq_self
#print axioms Found.Pnp2435.take_app
#print axioms Found.Pnp2435.drop_app
#print axioms Found.Pnp2435.lf_val
