/-
  T330 piece 319. found/Pnp319 -- the layered circuit of a local machine has a short code: the
  truth table of its rule (route W, circuit side; the input of a circuit-satisfiability algorithm).

  The table of a function g of n bits (tbl n g) lists its values in Shannon order (first bit true,
  then false), 2^n bits (len_tbl); lk n t w reads the entry of w (lk_tbl: lk n (tbl n g) w = g w
  for |w| = n), also from a table followed by anything (lk_app). The code of a rule delta with k
  bits per cell is the k tables of its output bits one after another (encR), k 2^(3k) bits; the
  decoded rule decR (encR delta k) k agrees with delta on every window of 3k bits and every bit
  b < k (dec_rule). So the layered circuit of Pnp314 is given by encR delta k together with k, W, T,
  the pins and the output wires.
    * takeN, dropN, tbl, lk, blocks, encR, decR;
    * take_app, drop_app, drop_add, len_tbl, lk_tbl, take_app_l, drop_app_l, len_take, len_drop, add_rc, lk_app,
      drop_blocks, dec_rule.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp318

namespace Found.Pnp319

open Found.Pnp9 (pow2)
open Found.Pnp314 (len_app)

def takeN : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: takeN n l

def dropN : Nat -> List Bool -> List Bool
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropN n l

theorem take_app : forall A B : List Bool, takeN A.length (A ++ B) = A
  | [], _ => by
    show takeN 0 _ = []
    rfl
  | a :: A, B => congrArg (List.cons a) (take_app A B)

theorem drop_app : forall A B : List Bool, dropN A.length (A ++ B) = B
  | [], _ => rfl
  | _ :: A, B => drop_app A B

theorem drop_add (m : Nat) : forall (n : Nat) (l : List Bool), dropN (n + m) l = dropN n (dropN m l) := by
  induction m with
  | zero => intro n l; rfl
  | succ m ih =>
    intro n l
    cases l with
    | nil =>
      show dropN (n + m + 1) [] = dropN n []
      cases n <;> rfl
    | cons a l =>
      show dropN (n + m) l = dropN n (dropN m l)
      exact ih n l

/-- The table of g on n bits, in Shannon order. -/
def tbl : Nat -> (List Bool -> Bool) -> List Bool
  | 0, g => [g []]
  | n + 1, g => tbl n (fun x => g (true :: x)) ++ tbl n (fun x => g (false :: x))

/-- The entry of w in a table of n bits. -/
def lk : Nat -> List Bool -> List Bool -> Bool
  | 0, [], _ => false
  | 0, a :: _, _ => a
  | _ + 1, _, [] => false
  | n + 1, t, true :: w => lk n (takeN (pow2 n) t) w
  | n + 1, t, false :: w => lk n (dropN (pow2 n) t) w

theorem len_tbl : forall (n : Nat) (g : List Bool -> Bool), (tbl n g).length = pow2 n
  | 0, _ => rfl
  | n + 1, g => by
    show (tbl n (fun x => g (true :: x)) ++ tbl n (fun x => g (false :: x))).length = pow2 n + pow2 n
    rw [len_app, len_tbl n, len_tbl n]

theorem lk_tbl : forall (n : Nat) (g : List Bool -> Bool) (w : List Bool), w.length = n -> lk n (tbl n g) w = g w
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, g, true :: w, h => by
    show lk n (takeN (pow2 n) (tbl n (fun x => g (true :: x)) ++ tbl n (fun x => g (false :: x)))) w = g (true :: w)
    rw [<- len_tbl n (fun x => g (true :: x)), take_app]
    exact lk_tbl n (fun x => g (true :: x)) w (Nat.succ.inj h)
  | n + 1, g, false :: w, h => by
    show lk n (dropN (pow2 n) (tbl n (fun x => g (true :: x)) ++ tbl n (fun x => g (false :: x)))) w = g (false :: w)
    rw [<- len_tbl n (fun x => g (true :: x)), drop_app]
    exact lk_tbl n (fun x => g (false :: x)) w (Nat.succ.inj h)

theorem take_app_l : forall (n : Nat) (A B : List Bool), n <= A.length -> takeN n (A ++ B) = takeN n A
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => Nat.noConfusion (Nat.le_zero.mp h)
  | n + 1, a :: A, B, h => congrArg (List.cons a) (take_app_l n A B (Nat.le_of_succ_le_succ h))

theorem drop_app_l : forall (n : Nat) (A B : List Bool), n <= A.length -> dropN n (A ++ B) = dropN n A ++ B
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => Nat.noConfusion (Nat.le_zero.mp h)
  | n + 1, _ :: A, B, h => drop_app_l n A B (Nat.le_of_succ_le_succ h)

theorem len_take : forall (n : Nat) (A : List Bool), n <= A.length -> (takeN n A).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => Nat.noConfusion (Nat.le_zero.mp h)
  | n + 1, _ :: A, h => congrArg Nat.succ (len_take n A (Nat.le_of_succ_le_succ h))

theorem len_drop : forall (n : Nat) (A : List Bool), (dropN n A).length + n = A.length \/ A.length < n
  | 0, _ => Or.inl rfl
  | _ + 1, [] => Or.inr (Nat.zero_lt_succ _)
  | n + 1, _ :: A => by
    cases len_drop n A with
    | inl h => exact Or.inl (congrArg Nat.succ h)
    | inr h => exact Or.inr (Nat.succ_lt_succ h)

theorem add_rc : forall m a b : Nat, a + m = b + m -> a = b
  | 0, _, _, h => h
  | m + 1, a, b, h => add_rc m a b (Nat.succ.inj h)

/-- Reading a table followed by anything. -/
theorem lk_app : forall (n : Nat) (A B : List Bool) (w : List Bool), A.length = pow2 n -> lk n (A ++ B) w = lk n A w
  | 0, [], _, _, h => Nat.noConfusion h
  | 0, a :: _, _, _, _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | n + 1, A, B, true :: w, h => by
    show lk n (takeN (pow2 n) (A ++ B)) w = lk n (takeN (pow2 n) A) w
    have hl : pow2 n <= A.length := by
      rw [h]
      exact Nat.le_add_right _ _
    rw [take_app_l (pow2 n) A B hl]
  | n + 1, A, B, false :: w, h => by
    show lk n (dropN (pow2 n) (A ++ B)) w = lk n (dropN (pow2 n) A) w
    have hl : pow2 n <= A.length := by
      rw [h]
      exact Nat.le_add_right _ _
    rw [drop_app_l (pow2 n) A B hl]
    cases len_drop (pow2 n) A with
    | inl e =>
      have e' : (dropN (pow2 n) A).length = pow2 n := by
        rw [h] at e
        exact add_rc (pow2 n) _ _ e
      exact lk_app n (dropN (pow2 n) A) B w e'
    | inr e => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e hl))

/-- The tables of the output bits s, s + 1, ..., s + n - 1. -/
def blocks (delta : List Bool -> Nat -> Bool) (m : Nat) : Nat -> Nat -> List Bool
  | _, 0 => []
  | s, n + 1 => tbl m (fun w => delta w s) ++ blocks delta m (s + 1) n

/-- The code of a rule with k bits per cell. -/
def encR (delta : List Bool -> Nat -> Bool) (k : Nat) : List Bool := blocks delta (k + (k + k)) 0 k

/-- The rule read back from its code. -/
def decR (t : List Bool) (k : Nat) : List Bool -> Nat -> Bool :=
  fun w b => lk (k + (k + k)) (dropN (b * pow2 (k + (k + k))) t) w

theorem drop_blocks (delta : List Bool -> Nat -> Bool) (m : Nat) : forall (b s n : Nat), b < n ->
    Exists fun B => dropN (b * pow2 m) (blocks delta m s n) = tbl m (fun w => delta w (s + b)) ++ B
  | _, _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, s, n + 1, _ => by
    refine Exists.intro (blocks delta m (s + 1) n) ?_
    show dropN (0 * pow2 m) _ = _
    rw [Nat.zero_mul]
    rfl
  | b + 1, s, n + 1, h => by
    have ⟨B, e⟩ := drop_blocks delta m b (s + 1) n (Nat.lt_of_succ_lt_succ h)
    refine Exists.intro B ?_
    show dropN ((b + 1) * pow2 m) (tbl m (fun w => delta w s) ++ blocks delta m (s + 1) n) = _
    rw [Nat.succ_mul, drop_add, <- len_tbl m (fun w => delta w s), drop_app, len_tbl, e, Nat.add_succ, Nat.succ_add]
    rfl

/-- The decoded rule is the rule on windows of 3k bits and output bits below k. -/
theorem dec_rule (delta : List Bool -> Nat -> Bool) (k : Nat) (w : List Bool) (hw : w.length = k + (k + k))
    (b : Nat) (hb : b < k) : decR (encR delta k) k w b = delta w b := by
  have ⟨B, e⟩ := drop_blocks delta (k + (k + k)) b 0 k hb
  show lk (k + (k + k)) (dropN (b * pow2 (k + (k + k))) (blocks delta (k + (k + k)) 0 k)) w = delta w b
  rw [e, lk_app _ _ _ _ (len_tbl _ _), lk_tbl _ _ _ hw, Nat.zero_add]

end Found.Pnp319

#print axioms Found.Pnp319.take_app
#print axioms Found.Pnp319.drop_app
#print axioms Found.Pnp319.drop_add
#print axioms Found.Pnp319.len_tbl
#print axioms Found.Pnp319.lk_tbl
#print axioms Found.Pnp319.take_app_l
#print axioms Found.Pnp319.drop_app_l
#print axioms Found.Pnp319.len_take
#print axioms Found.Pnp319.len_drop
#print axioms Found.Pnp319.add_rc
#print axioms Found.Pnp319.lk_app
#print axioms Found.Pnp319.drop_blocks
#print axioms Found.Pnp319.dec_rule
