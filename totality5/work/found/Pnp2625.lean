/-
  T330 piece 2625. found/Pnp2625 -- W53s attack (a), step a1: the binomial potential of a greedy restriction.
  For a gate whose support meets the free variables in s places, the potential is C(s, k). Removing one free variable
  v (fixing it) lowers s by [v in support]. Summed over the f free variables, the new potentials plus k C(s, k) equal
  f C(s, k) (avg_one): there are s choices that lower s and f - s that keep it, and s C(s-1, k) + k C(s, k) = s C(s, k)
  (step_id, from the absorption identity absorb and Pascal). This is the exact averaging behind fixing, one at a time,
  the variable that lowers the total potential the most.
    * cN, cN_zero, cN_0succ, absorb, step_id, cntF, sc, fc, sb, cnt_congr, sc_upd, avgS, fc_split, upd_val, avg_split,
      avg_zero, kcN0, avg_one.
  CIC dependence: none.
-/
import found.Pnp2622
namespace Found.Pnp2625
set_option autoImplicit false
open Found.Pnp2619 (upd le_ne_lt beq_symm beq_lt)

/-- Binomial coefficients. -/
def cN : Nat -> Nat -> Nat
  | 0 => fun k => match k with
    | 0 => 1
    | _ + 1 => 0
  | s + 1 => fun k => match k with
    | 0 => 1
    | k + 1 => cN s k + cN s (k + 1)

theorem cN_zero (s : Nat) : cN s 0 = 1 := by cases s <;> rfl
theorem cN_0succ (k : Nat) : cN 0 (k + 1) = 0 := rfl

/-- **Absorption: (k+1) C(s+1, k+1) = (s+1) C(s, k).** -/
theorem absorb : forall s k : Nat, (k + 1) * cN (s + 1) (k + 1) = (s + 1) * cN s k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show (k + 2) * (cN 0 (k + 1) + cN 0 (k + 2)) = 1 * cN 0 (k + 1)
    rw [cN_0succ, cN_0succ]; rfl
  | s + 1, 0 => by
    show 1 * (cN (s + 1) 0 + cN (s + 1) 1) = (s + 2) * cN (s + 1) 0
    have h' : 1 * cN (s + 1) 1 = (s + 1) * cN s 0 := absorb s 0
    rw [cN_zero, Nat.one_mul, Nat.mul_one] at h'
    rw [cN_zero, h']; lib_nat
  | s + 1, k + 1 => by
    show (k + 2) * (cN (s + 1) (k + 1) + cN (s + 1) (k + 2)) = (s + 2) * cN (s + 1) (k + 1)
    have h1 := absorb s k
    have h2 := absorb s (k + 1)
    have e : (k + 2) * (cN (s + 1) (k + 1) + cN (s + 1) (k + 2)) =
        ((k + 1) * cN (s + 1) (k + 1) + cN (s + 1) (k + 1)) + (k + 2) * cN (s + 1) (k + 2) := by lib_nat
    rw [e, h1, h2]
    show (s + 1) * cN s k + cN (s + 1) (k + 1) + (s + 1) * cN s (k + 1) = (s + 2) * cN (s + 1) (k + 1)
    have e2 : cN (s + 1) (k + 1) = cN s k + cN s (k + 1) := rfl
    rw [e2]; lib_nat

/-- **(s+1) C(s, k) + k C(s+1, k) = (s+1) C(s+1, k).** -/
theorem step_id (s : Nat) : forall k, (s + 1) * cN s k + k * cN (s + 1) k = (s + 1) * cN (s + 1) k
  | 0 => by rw [cN_zero, cN_zero, Nat.zero_mul, Nat.add_zero]
  | k + 1 => by
    rw [absorb s k]
    show (s + 1) * cN s (k + 1) + (s + 1) * cN s k = (s + 1) * (cN s k + cN s (k + 1))
    rw [Nat.mul_add, Nat.add_comm]

/-- Number of positions below m where both predicates hold. -/
def cntF (p : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | m + 1 => cntF p m + cond (p m) 1 0

/-- The free part of a support and the number of free variables. -/
def sc (fr mem : Nat -> Bool) (m : Nat) : Nat := cntF (fun v => fr v && mem v) m
def fc (fr : Nat -> Bool) (m : Nat) : Nat := cntF fr m

theorem cnt_congr (p q : Nat -> Bool) : forall m, (forall v, v < m -> p v = q v) -> cntF p m = cntF q m
  | 0, _ => rfl
  | m + 1, h => by
    show cntF p m + cond (p m) 1 0 = cntF q m + cond (q m) 1 0
    rw [cnt_congr p q m (fun v hv => h v (Nat.lt_succ_of_lt hv)), h m (Nat.lt_succ_self m)]

/-- Fixing a free variable v < m of the support lowers the free support by one. -/
theorem sc_upd (fr mem : Nat -> Bool) (v : Nat) : forall m, v < m -> fr v = true ->
    sc (upd fr v false) mem m + cond (mem v) 1 0 = sc fr mem m
  | 0, h, _ => absurd h (Nat.not_lt_zero v)
  | m + 1, h, hf => by
    show cntF (fun u => upd fr v false u && mem u) m + cond (upd fr v false m && mem m) 1 0 + cond (mem v) 1 0 =
      cntF (fun u => fr u && mem u) m + cond (fr m && mem m) 1 0
    cases e : Nat.beq m v with
    | true =>
      have ev : m = v := Nat.eq_of_beq_eq_true e
      have eu : upd fr v false m = false := by show cond (Nat.beq m v) false (fr m) = false; rw [e]; rfl
      have ec : cntF (fun u => upd fr v false u && mem u) m = cntF (fun u => fr u && mem u) m :=
        cnt_congr _ _ m (fun u hu => by
          show (cond (Nat.beq u v) false (fr u) && mem u) = (fr u && mem u)
          rw [beq_lt u v (by rw [<- ev]; exact hu)]; rfl)
      rw [eu, ec, ev, hf]
      cases mem v <;> rfl
    | false =>
      have hv : v < m := le_ne_lt v m (Nat.le_of_lt_succ h) e
      have eu : upd fr v false m = fr m := by show cond (Nat.beq m v) false (fr m) = fr m; rw [e]; rfl
      have ih : cntF (fun u => upd fr v false u && mem u) m + cond (mem v) 1 0 = cntF (fun u => fr u && mem u) m :=
        sc_upd fr mem v m hv hf
      rw [eu, Nat.add_right_comm, ih]

/-- The averaged potential, summed over the free variables below m. -/
def avgS (fr mem : Nat -> Bool) (N k : Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => avgS fr mem N k m + cond (fr m) (cN (sc (upd fr m false) mem N) k) 0

def sb (fr mem : Nat -> Bool) (m : Nat) : Nat := cntF (fun v => fr v && !(mem v)) m

theorem split_c (a b : Bool) : cond a 1 0 = cond (a && b) 1 0 + cond (a && !b) 1 0 := by
  cases a <;> cases b <;> rfl

theorem fc_split (fr mem : Nat -> Bool) : forall m, fc fr m = sc fr mem m + sb fr mem m
  | 0 => rfl
  | m + 1 => by
    show cntF fr m + cond (fr m) 1 0 = cntF (fun v => fr v && mem v) m + cond (fr m && mem m) 1 0 +
      (cntF (fun v => fr v && !(mem v)) m + cond (fr m && !(mem m)) 1 0)
    have ih := fc_split fr mem m
    have ih' : cntF fr m = cntF (fun v => fr v && mem v) m + cntF (fun v => fr v && !(mem v)) m := ih
    rw [ih', split_c (fr m) (mem m)]
    lib_nat

theorem upd_val (fr mem : Nat -> Bool) (N s v : Nat) (hv : v < N) (hf : fr v = true) (hs : sc fr mem N = s + 1) :
    sc (upd fr v false) mem N = cond (mem v) s (s + 1) := by
  have h := sc_upd fr mem v N hv hf
  rw [hs] at h
  cases e : mem v with
  | true => rw [e] at h; exact Nat.succ.inj h
  | false => rw [e] at h; exact h

theorem avg_split (fr mem : Nat -> Bool) (N k s : Nat) (hs : sc fr mem N = s + 1) : forall m, m ≤ N ->
    avgS fr mem N k m = sc fr mem m * cN s k + sb fr mem m * cN (s + 1) k
  | 0, _ => by show 0 = 0 * cN s k + 0 * cN (s + 1) k; rw [Nat.zero_mul, Nat.zero_mul]
  | m + 1, hm => by
    have ih := avg_split fr mem N k s hs m (Nat.le_of_succ_le hm)
    show avgS fr mem N k m + cond (fr m) (cN (sc (upd fr m false) mem N) k) 0 =
      (cntF (fun v => fr v && mem v) m + cond (fr m && mem m) 1 0) * cN s k +
      (cntF (fun v => fr v && !(mem v)) m + cond (fr m && !(mem m)) 1 0) * cN (s + 1) k
    rw [ih]
    cases ef : fr m with
    | false =>
      show sc fr mem m * cN s k + sb fr mem m * cN (s + 1) k + 0 = (sc fr mem m + 0) * cN s k + (sb fr mem m + 0) * cN (s + 1) k
      rfl
    | true =>
      rw [upd_val fr mem N s m hm ef hs]
      cases em : mem m with
      | true =>
        show sc fr mem m * cN s k + sb fr mem m * cN (s + 1) k + cN s k = (sc fr mem m + 1) * cN s k + (sb fr mem m + 0) * cN (s + 1) k
        lib_nat
      | false =>
        show sc fr mem m * cN s k + sb fr mem m * cN (s + 1) k + cN (s + 1) k = (sc fr mem m + 0) * cN s k + (sb fr mem m + 1) * cN (s + 1) k
        lib_nat

theorem avg_zero (fr mem : Nat -> Bool) (N k : Nat) (hs : sc fr mem N = 0) : forall m, m ≤ N ->
    avgS fr mem N k m = fc fr m * cN 0 k
  | 0, _ => by show 0 = 0 * cN 0 k; rw [Nat.zero_mul]
  | m + 1, hm => by
    have ih := avg_zero fr mem N k hs m (Nat.le_of_succ_le hm)
    show avgS fr mem N k m + cond (fr m) (cN (sc (upd fr m false) mem N) k) 0 = (cntF fr m + cond (fr m) 1 0) * cN 0 k
    rw [ih]
    cases ef : fr m with
    | false => show fc fr m * cN 0 k + 0 = (cntF fr m + 0) * cN 0 k; rfl
    | true =>
      have h := sc_upd fr mem m N hm ef
      rw [hs] at h
      have e0 : sc (upd fr m false) mem N = 0 := by
        cases q : sc (upd fr m false) mem N with
        | zero => rfl
        | succ r => rw [q] at h; revert h; cases mem m <;> intro h <;> cases h
      rw [e0]
      show fc fr m * cN 0 k + cN 0 k = (fc fr m + 1) * cN 0 k
      lib_nat

theorem kcN0 : forall k, k * cN 0 k = 0
  | 0 => rfl
  | k + 1 => by rw [cN_0succ, Nat.mul_zero]

/-- **The averaged potential: summed over the free variables, the new potentials plus k C(s, k) equal f C(s, k).** -/
theorem avg_one (fr mem : Nat -> Bool) (N k : Nat) :
    avgS fr mem N k N + k * cN (sc fr mem N) k = fc fr N * cN (sc fr mem N) k := by
  cases hs : sc fr mem N with
  | zero =>
    rw [avg_zero fr mem N k hs N (Nat.le_refl N), kcN0, Nat.add_zero]
  | succ s =>
    rw [avg_split fr mem N k s hs N (Nat.le_refl N), fc_split fr mem N, hs]
    have e := step_id s k
    have e2 : (s + 1) * cN s k + sb fr mem N * cN (s + 1) k + k * cN (s + 1) k =
        ((s + 1) * cN s k + k * cN (s + 1) k) + sb fr mem N * cN (s + 1) k := by lib_nat
    rw [e2, e]; lib_nat

end Found.Pnp2625

#print axioms Found.Pnp2625.cN_zero
#print axioms Found.Pnp2625.cN_0succ
#print axioms Found.Pnp2625.absorb
#print axioms Found.Pnp2625.step_id
#print axioms Found.Pnp2625.cnt_congr
#print axioms Found.Pnp2625.sc_upd
#print axioms Found.Pnp2625.split_c
#print axioms Found.Pnp2625.fc_split
#print axioms Found.Pnp2625.upd_val
#print axioms Found.Pnp2625.avg_split
#print axioms Found.Pnp2625.avg_zero
#print axioms Found.Pnp2625.kcN0
#print axioms Found.Pnp2625.avg_one
