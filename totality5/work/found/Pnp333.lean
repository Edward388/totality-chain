/-
  T330 piece 333. found/Pnp333 -- the leaf bound for the branching search on clauses of at most
  k + 1 literals (route W, algorithmic side: Monien--Speckenmeyer for every clause width).

  Bk k m = 1 + B(m-1) + ... + B(m-k-1) (missing terms 0): kept as a window Wk k m of the last k + 1
  values, shifted one step at a time (initL drops the last entry), so the recursion is structural.
  The first j <= k + 1 entries of the window at m + j are B(m+j-1), ..., B(m) (W_pre), hence the
  branching count Gk j f = 1 + B(f) + ... + B(f+j-1) is at most Bk (f + j) (G_le); and
  Bk (m+1) <= 2 Bk m (B_dbl).
    * initL, sumL, zeros, Wk, Bk, pre, Gk;
    * len_init, init_app, sum_app, sum_init, len_zeros, len_W, len_pre, len_app, W_pre, G_pre,
      B_pos, G_le, B_dbl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp332

namespace Found.Pnp333

def initL : List Nat -> List Nat
  | [] => []
  | [_] => []
  | a :: b :: l => a :: initL (b :: l)

def sumL : List Nat -> Nat
  | [] => 0
  | a :: l => a + sumL l

def zeros : Nat -> List Nat
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- The window [B(m-1), ..., B(m-k-1)]. -/
def Wk (k : Nat) : Nat -> List Nat
  | 0 => zeros (k + 1)
  | m + 1 => (1 + sumL (Wk k m)) :: initL (Wk k m)

def Bk (k m : Nat) : Nat := 1 + sumL (Wk k m)

/-- [B(m+j-1), ..., B(m)]. -/
def pre (k m : Nat) : Nat -> List Nat
  | 0 => []
  | j + 1 => Bk k (m + j) :: pre k m j

def Gk (k : Nat) : Nat -> Nat -> Nat
  | 0, _ => 1
  | j + 1, f => Bk k (f + j) + Gk k j f

theorem len_init : forall (a : Nat) (l : List Nat), (initL (a :: l)).length = l.length
  | _, [] => rfl
  | _, b :: l => congrArg Nat.succ (len_init b l)

theorem init_app (b : Nat) (R : List Nat) : forall p : List Nat, initL (p ++ b :: R) = p ++ initL (b :: R)
  | [] => rfl
  | [_] => rfl
  | a :: a' :: p => congrArg (List.cons a) (init_app b R (a' :: p))

theorem sum_app (R : List Nat) : forall p : List Nat, sumL (p ++ R) = sumL p + sumL R
  | [] => (Nat.zero_add _).symm
  | a :: p => by
    show a + sumL (p ++ R) = a + sumL p + sumL R
    rw [sum_app R p, Nat.add_assoc]

theorem sum_init : forall l : List Nat, sumL (initL l) <= sumL l
  | [] => Nat.le_refl 0
  | [a] => Nat.zero_le (a + 0)
  | a :: b :: l => Nat.add_le_add_left (sum_init (b :: l)) a

theorem len_zeros : forall n, (zeros n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zeros n)

theorem len_W (k : Nat) : forall m, (Wk k m).length = k + 1
  | 0 => len_zeros (k + 1)
  | m + 1 => by
    show (initL (Wk k m)).length + 1 = k + 1
    have h := len_W k m
    revert h
    cases Wk k m with
    | nil => exact fun h => nomatch h
    | cons a l => exact fun h => congrArg Nat.succ ((len_init a l).trans (Nat.succ.inj h))

theorem len_pre (k m : Nat) : forall j, (pre k m j).length = j
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (len_pre k m j)

theorem len_app (R : List Nat) : forall p : List Nat, (p ++ R).length = p.length + R.length
  | [] => (Nat.zero_add _).symm
  | _ :: p => by
    show (p ++ R).length + 1 = p.length + 1 + R.length
    rw [len_app R p, Nat.add_right_comm]

/-- The first j entries of the window at m + j. -/
theorem W_pre (k m : Nat) : forall j, j <= k + 1 -> Exists fun R => Wk k (m + j) = pre k m j ++ R
  | 0, _ => ⟨Wk k m, rfl⟩
  | j + 1, hj => by
    have ⟨R, e⟩ := W_pre k m j (Nat.le_of_succ_le hj)
    have hl : (pre k m j ++ R).length = k + 1 := e ▸ len_W k (m + j)
    rw [len_app, len_pre] at hl
    cases R with
    | nil =>
      rw [Nat.add_zero] at hl
      exact absurd (hl ▸ hj) (Nat.not_succ_le_self _)
    | cons b R' =>
      refine ⟨initL (b :: R'), ?_⟩
      show (1 + sumL (Wk k (m + j))) :: initL (Wk k (m + j)) = Bk k (m + j) :: (pre k m j ++ initL (b :: R'))
      have e2 : initL (Wk k (m + j)) = pre k m j ++ initL (b :: R') := by rw [e, init_app]
      rw [e2]
      rfl

theorem G_pre (k f : Nat) : forall j, Gk k j f = 1 + sumL (pre k f j)
  | 0 => rfl
  | j + 1 => by
    show Bk k (f + j) + Gk k j f = 1 + (Bk k (f + j) + sumL (pre k f j))
    rw [G_pre k f j, Nat.add_left_comm]

theorem B_pos (k m : Nat) : 1 <= Bk k m := Nat.le_add_right 1 _

/-- Branching over j <= k + 1 literals from f + j free variables: at most Bk (f + j) leaves. -/
theorem G_le (k f j : Nat) (hj : j <= k + 1) : Gk k j f <= Bk k (f + j) := by
  have ⟨R, e⟩ := W_pre k f j hj
  rw [G_pre]
  show 1 + sumL (pre k f j) <= 1 + sumL (Wk k (f + j))
  rw [e, sum_app]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) 1

theorem B_dbl (k m : Nat) : Bk k (m + 1) <= Bk k m + Bk k m := by
  show 1 + (1 + sumL (Wk k m) + sumL (initL (Wk k m))) <= Bk k m + (1 + sumL (Wk k m))
  have h : 1 + sumL (initL (Wk k m)) <= 1 + sumL (Wk k m) := Nat.add_le_add_left (sum_init _) 1
  rw [<- Nat.add_assoc, Nat.add_comm 1 (1 + sumL (Wk k m)), Nat.add_assoc]
  exact Nat.add_le_add_left h _

end Found.Pnp333

#print axioms Found.Pnp333.len_init
#print axioms Found.Pnp333.init_app
#print axioms Found.Pnp333.sum_app
#print axioms Found.Pnp333.sum_init
#print axioms Found.Pnp333.len_zeros
#print axioms Found.Pnp333.len_W
#print axioms Found.Pnp333.len_pre
#print axioms Found.Pnp333.len_app
#print axioms Found.Pnp333.W_pre
#print axioms Found.Pnp333.G_pre
#print axioms Found.Pnp333.B_pos
#print axioms Found.Pnp333.G_le
#print axioms Found.Pnp333.B_dbl
