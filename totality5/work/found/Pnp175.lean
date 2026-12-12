/-
  T330 piece 175. found/Pnp175 -- the bounded-depth Frege lower bound for the pigeonhole
  principle (proof complexity ladder, step 3).

  Schedule for t = s + 1, K = t + t: the free sizes from the bottom level up are
  g 0 = 4K, g (n + 1) = stp (g n) with stp m = m + pred (Z m Z m) (Z = Zof t m of Pnp174);
  the board has N = Nsch t D = g D holes, level j has ms j = gD D j free holes (gD reads g
  backwards, gD_step), Ls j = N - ms j matched pigeons (Lsch, lsch_add) and q_j = Z Z.
  Every condition of php_lower holds (level_ok, pq_le), so for every Tait refutation d of the
  pigeonhole sequents PHP(N + 1, N) (code var N) whose node formulas have depth <= D (D >= 1),
  the number of subformula occurrences used at its nodes is at least E^t, E = 3^K 3^K:
  php_bd_lower.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp174

namespace Found.Pnp175

open Found.Pnp65 (var)
open Found.Pnp124 (rng)
open Found.Pnp132 (Fm depth TD)
open Found.Pnp135 (phpH)
open Found.Pnp168 (need)
open Found.Pnp170 (lt_succ_cases)
open Found.Pnp173 (fsz php_lower)
open Found.Pnp174 (Zof Eof level_ok pq_le)

def rr (t m : Nat) : Nat := Nat.pred (Zof t m * Zof t m)
def stp (t m : Nat) : Nat := m + rr t m

def g (t : Nat) : Nat -> Nat
  | 0 => t + t + (t + t) + (t + t) + (t + t)
  | n + 1 => stp t (g t n)

def gD (t : Nat) : Nat -> Nat -> Nat
  | 0, 0 => g t 0
  | 0, _ + 1 => g t 0
  | n + 1, 0 => g t (n + 1)
  | n + 1, j + 1 => gD t n j

def Nsch (t D : Nat) : Nat := g t D

def Lsch (t D : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => Lsch t D j + rr t (gD t D (j + 1))

theorem succ_pred' : forall n : Nat, 1 <= n -> Nat.pred n + 1 = n
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

theorem gD0 (t : Nat) : forall n, gD t n 0 = g t n
  | 0 => rfl
  | _ + 1 => rfl

theorem gD_step (t : Nat) : forall n j, j < n -> gD t n j = stp t (gD t n (j + 1))
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | d + 1, 0, _ => by
    show stp t (g t d) = stp t (gD t d 0)
    rw [gD0]
  | n + 1, j + 1, h => gD_step t n j (Nat.lt_of_succ_lt_succ h)

theorem g_ge (t : Nat) : forall n, g t 0 <= g t n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (g_ge t n) (Nat.le_add_right (g t n) (rr t (g t n)))

theorem gD_ge (t : Nat) : forall n j, g t 0 <= gD t n j
  | 0, 0 => Nat.le_refl _
  | n + 1, 0 => g_ge t (n + 1)
  | 0, _ + 1 => Nat.le_refl _
  | n + 1, j + 1 => gD_ge t n j

theorem lsch_add (t D : Nat) : forall j, j <= D -> Lsch t D j + gD t D j = Nsch t D
  | 0, _ => by
    show 0 + gD t D 0 = g t D
    rw [Nat.zero_add, gD0]
  | j + 1, h => by
    have ih := lsch_add t D j (Nat.le_of_succ_le h)
    rw [gD_step t D j h] at ih
    show Lsch t D j + rr t (gD t D (j + 1)) + gD t D (j + 1) = Nsch t D
    rw [Nat.add_assoc, Nat.add_comm (rr t (gD t D (j + 1))) (gD t D (j + 1))]
    exact ih

theorem k4_le (s : Nat) : s + 1 + (s + 1) + 1 <= g (s + 1) 0 := by
  show s + 1 + (s + 1) + 1 <= s + 1 + (s + 1) + (s + 1 + (s + 1)) + (s + 1 + (s + 1)) + (s + 1 + (s + 1))
  refine Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 (s + 1 + s)) _) ?_
  refine Nat.le_trans (Nat.le_add_right _ (s + 1 + (s + 1))) ?_
  exact Nat.le_add_right _ (s + 1 + (s + 1))

theorem php_bd_lower (s D : Nat) (hD1 : 1 <= D)
    (d : TD (phpH (var (Nsch (s + 1) D)) (rng (Nsch (s + 1) D + 1)) (rng (Nsch (s + 1) D))) [])
    (hd : forall A, A ∈ need d -> depth A <= D) :
    Eof (s + 1) ^ (s + 1) <= fsz (Nsch (s + 1) D) d := by
  cases Nat.lt_or_ge (fsz (Nsch (s + 1) D) d) (Eof (s + 1) ^ (s + 1)) with
  | inr h => exact h
  | inl h =>
    exfalso
    have hm : forall j, s + 1 + (s + 1) + 1 <= gD (s + 1) D j := fun j => Nat.le_trans (k4_le s) (gD_ge _ D j)
    have hZ : forall j, rr (s + 1) (gD (s + 1) D (j + 1)) + 1 =
        Zof (s + 1) (gD (s + 1) D (j + 1)) * Zof (s + 1) (gD (s + 1) D (j + 1)) := fun j =>
      succ_pred' _ (Nat.le_trans (Found.Pnp174.one_le_mul _ _ (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hm (j + 1)))) (pq_le _ _))
    exact php_lower (Nsch (s + 1) D) D (s + 1 + (s + 1)) (s + 1) (Lsch (s + 1) D) (gD (s + 1) D)
      (fun j => rr (s + 1) (gD (s + 1) D (j + 1)) + 1) hD1 (Nat.succ_le_succ (Nat.zero_le _))
      (fun j hj => lsch_add (s + 1) D j hj) (fun j _ => gD_ge _ D j) rfl (fun _ _ => rfl)
      (fun j _ => by show _ <= rr (s + 1) (gD (s + 1) D (j + 1)) + 1; rw [hZ j]; exact pq_le _ _) (fun _ _ => Nat.succ_le_succ (Nat.zero_le _))
      (Nat.le_succ _) d hd
      (fun j _ => by show _ < (rr (s + 1) (gD (s + 1) D (j + 1)) + 1) ^ (s + 1); rw [hZ j]; exact level_ok s _ _ (hm (j + 1)) h)

end Found.Pnp175

#print axioms Found.Pnp175.succ_pred'
#print axioms Found.Pnp175.gD0
#print axioms Found.Pnp175.gD_step
#print axioms Found.Pnp175.g_ge
#print axioms Found.Pnp175.gD_ge
#print axioms Found.Pnp175.lsch_add
#print axioms Found.Pnp175.k4_le
#print axioms Found.Pnp175.php_bd_lower
