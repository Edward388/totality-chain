/-
  T330 piece 838. found/Pnp838 -- walking a run of log records (route (a)-2, route R1: the loop
  of the local check visits every record once, in time linear in the log length).

  LoopAt: at o a pop of the unary counter Tc (empty goes to e), at o + 1 the record walk of Pnp837
  (exit o + 46), at o + 46 a jump back to o. With Tc = n ones, the position at record s, s + n <= T,
  every pc of the records below w, W = w ones and c, t, s2, s3 empty, the loop reaches e with the
  position at record s + n, Tc empty, the pcs of records s, ..., s + n - 1 pushed on s1 as ones
  (sumP), W again w ones and every other register kept; steps plus 6 ones (y i) are at most
  n (20 w + 25) + 1 + 6 ones (x i) (loop_run).
    * LoopAt, DistT, sumP; pc_cost, pc_le, cost2, loop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp837

namespace Found.Pnp838

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp835 (trs_app)
open Found.Pnp837 (WalkAt walk_run)

structure LoopAt (q : List IIns) (o k Tc c W s1 s2 s3 i t f e : Nat) : Prop where
  pp : inthI q o = some (.base (.pop Tc e (o + 1) (o + 1)))
  wk : WalkAt q (o + 1) k c W s1 s2 s3 i t f
  jb : inthI q (o + 46) = some (.base (.jmp o))

structure DistT (Tc c W s1 s2 s3 i t : Nat) : Prop where
  c : Nat.beq Tc c = false
  W : Nat.beq Tc W = false
  s1 : Nat.beq Tc s1 = false
  s2 : Nat.beq Tc s2 = false
  s3 : Nat.beq Tc s3 = false
  i : Nat.beq Tc i = false
  t : Nat.beq Tc t = false

/-- The sum of the pcs of records s, ..., s + n - 1. -/
def sumP (lg : Nat -> Ev) (s : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => (lg s).pc + sumP lg (s + 1) n

theorem pc_cost (p m a N : Nat) (h : N <= 20 * p + 15 * m + 23 + a) : 1 + N + 1 <= 20 * (p + m) + 25 + a := by
  have e1 : 1 + N + 1 = N + 2 := by lib_nat
  have e2 : 20 * (p + m) + 25 + a = 20 * p + 15 * m + 23 + a + (5 * m + 2) := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add h (Nat.le_add_left 2 (5 * m))

theorem pc_le (p m : Nat) : 20 * p + 15 * m + 23 + 2 <= 20 * (p + m) + 25 := by
  have e : 20 * (p + m) + 25 = 20 * p + 15 * m + 23 + 2 + 5 * m := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem cost2 (N1 N3 a b c P Q R : Nat) (h1 : N1 + b <= P + a) (h3 : N3 + c <= R + 1 + b) (hq : P + 2 <= Q) :
    1 + N1 + 1 + N3 + c <= R + Q + 1 + a := by
  have h := Nat.add_le_add h1 h3
  have e1 : N1 + b + (N3 + c) = N1 + N3 + c + b := by lib_nat
  have e2 : P + a + (R + 1 + b) = P + a + R + 1 + b := by lib_nat
  rw [e1, e2] at h
  have h' := Found.Pnp834.le_cancel_r _ _ b h
  have e3 : 1 + N1 + 1 + N3 + c = N1 + N3 + c + 2 := by lib_nat
  have e4 : R + Q + 1 + a = Q + (a + R + 1) := by lib_nat
  have e5 : P + a + R + 1 + 2 = P + 2 + (a + R + 1) := by lib_nat
  rw [e3, e4]
  have h2 := Nat.add_le_add_right h' 2
  rw [e5] at h2
  exact Nat.le_trans h2 (Nat.add_le_add_right hq _)

theorem loop_run (xs : List (List Bool)) (q : List IIns) (o k Tc c W s1 s2 s3 i t f e : Nat)
    (h : LoopAt q o k Tc c W s1 s2 s3 i t f e) (D : Dist c W s1 s2 s3 i t) (DT : DistT Tc c W s1 s2 s3 i t)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hpc : forall u, u < T -> (lg u).pc < w) :
    forall (n s : Nat) (x : Nat -> List Bool), s + n <= T -> x Tc = trs n -> binV (x i) = s * (w + 2) ->
      x c = [] -> x W = trs w -> x t = [] -> x s2 = [] -> x s3 = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= n * (20 * w + 25) + 1 + 6 * ones (x i) /\
        IRuns xs q N o x e y /\ binV (y i) = (s + n) * (w + 2) /\ y s1 = trs (sumP lg s n) ++ x s1 /\
        y W = trs w /\ y c = [] /\ y t = [] /\ y s2 = [] /\ y s3 = [] /\ y Tc = [] /\
        forall r, Nat.beq r Tc = false -> Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false ->
          Nat.beq r s2 = false -> Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r
  | 0, s, x, _, hT, hx, hc, hW, ht, h2, h3 => by
    refine ⟨1, x, ?_, irun1_pop_nil xs q o Tc e (o + 1) (o + 1) h.pp x hT, hx, rfl, hW, hc, ht, h2, h3, hT,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
    rw [Nat.zero_mul, Nat.zero_add, Nat.add_comm]
    exact Nat.le_refl _
  | n + 1, s, x, hsn, hT, hx, hc, hW, ht, h2, h3 => by
    have r0 := irun1_pop_cons xs q o Tc e (o + 1) (o + 1) h.pp x true (trs n) hT
    let x1 := upd x Tc (trs n)
    have kx : forall r, Nat.beq Tc r = false -> x1 r = x r := fun r hr => upd_other x Tc r _ (beq_symm Tc r hr)
    have hs : s < T := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.add_le_add_left (Nat.succ_pos n) s)) hsn
    obtain ⟨m, hm⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt (hpc s hs))
    obtain ⟨N1, y1, b1, R1, i1, a1, W1, c1, t1, e2, e3, k1⟩ :=
      walk_run xs q (o + 1) k c W s1 s2 s3 i t f h.wk D w m lg T s hk hs hm (hpc s hs) x1
        (by rw [kx i DT.i]; exact hx) (by rw [kx c DT.c]; exact hc) (by rw [kx W DT.W]; exact hW)
        (by rw [kx t DT.t]; exact ht) (by rw [kx s2 DT.s2]; exact h2) (by rw [kx s3 DT.s3]; exact h3)
    have r2 := irun1_jmp xs q (o + 1 + 45) o h.jb y1
    have y1T : y1 Tc = trs n := by
      rw [k1 Tc DT.c DT.W DT.s1 DT.s2 DT.s3 DT.i DT.t]
      exact upd_same x Tc _
    have hsn' : s + 1 + n <= T := by rw [Nat.add_right_comm]; exact hsn
    obtain ⟨N3, y, b3, R3, i3, a3, W3, c3, t3, f2, f3, fT, k3⟩ :=
      loop_run xs q o k Tc c W s1 s2 s3 i t f e h D DT w lg T hk hpc n (s + 1) y1 hsn' y1T i1 c1 W1 t1 e2 e3
    refine ⟨1 + N1 + 1 + N3, y, ?_, ?_, ?_, ?_, W3, c3, t3, f2, f3, fT, ?_⟩
    · have hx1 : ones (x1 i) = ones (x i) := by rw [kx i DT.i]
      rw [hx1] at b1
      have hq := pc_le (lg s).pc m
      rw [← hm] at hq
      have eS : (n + 1) * (20 * w + 25) = n * (20 * w + 25) + (20 * w + 25) := Nat.succ_mul _ _
      rw [eS]
      exact cost2 N1 N3 (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y i)) (20 * (lg s).pc + 15 * m + 23)
        (20 * w + 25) (n * (20 * w + 25)) b1 b3 hq
    · exact iruns_seq xs q _ _ o o e x y1 y
        (iruns_seq xs q _ _ o (o + 1 + 45) o x y1 y1
          (iruns_seq xs q 1 _ o (o + 1) (o + 1 + 45) x x1 y1 r0 R1) r2) R3
    · rw [i3, Nat.add_right_comm]
      rfl
    · rw [a3, a1, ← Found.Owf140.app_assoc', trs_app, Nat.add_comm, kx s1 DT.s1]
      rfl
    · intro r rT rc rW r1 r2' r3 ri rt
      rw [k3 r rT rc rW r1 r2' r3 ri rt, k1 r rc rW r1 r2' r3 ri rt]
      exact kx r (beq_symm r Tc rT)

end Found.Pnp838

#print axioms Found.Pnp838.pc_cost
#print axioms Found.Pnp838.pc_le
#print axioms Found.Pnp838.cost2
#print axioms Found.Pnp838.loop_run
