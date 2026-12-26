/-
  lib/acc/AccStep2.lean — T46 shared library, P vs NP cell 5' (round 599, Yu ladder Y4k3). The E_x / d_x step of the
  claim "A(n, k-1) implies B(n, k)" in Yu's Theorem 7: if g u_n = c_0 (u_1 + x) + sum_v c_v v with d_x g = 0 and u_n,
  u_2, ..., u_{n-1} free of x, then g u_n + d_x(c_0) u_1^2 = sum_v (E_x c_v - u_1 d_x c_v) v (step2, the paper's (2)).
  Also: E_x and d_x pass through sums over forms free of x (Ex_sumL, Dx_sumL); ideal elements have no constant term
  (hi_IG, ig_deg0); a list may be reordered at its head (indep_swap); support bounds may be lowered (ms_le); forms of
  span(B) kill any multiple of PS B (kill_tail).
    Ex_sumL, Dx_sumL, hi_IG, ig_deg0, step2, indep_swap, ms_le, kill_tail
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDummy
namespace LibAccStep2
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst Ex Dx Ex_add Dx_add Ex_mul Dx_mul)
open LibAccTopDeg (degLe)
open LibAccALMTop (lin one_eq0)
open LibAccThm5Lin (Fld zeroAt Ex_lin Dx_lin)
open LibAccVecSp (lcF InSp)
open LibAccEch2 (Indep)
open LibAccQG (PS ps_kill)
open LibAccMS (MS IG)
open LibAccRDiv (Ex_of_Dx0 Dx_lin0 Ex_lin0)
open LibAccHiDeg (Hi hi_any0 low_zero)
open LibAccIGSum (sumL sumL_add sumL_mul sumL_neg ig_sum hi_sumL)

variable {R : Type} {K : CRing R}

theorem Ex_sumL (N x : Nat) (hx : x < N) : ∀ (L : List (Nat → R)) (a : Nat → Sq R N), (∀ v, v ∈ L → v x = K.zero) →
    Ex K N x (sumL K N a L) = sumL K N (fun i => Ex K N x (a i)) L
  | [], _, _ => LibAccSqZero.Ex_zero K N x
  | u :: L, a, h => by
    show Ex K N x ((sqR K N).add ((sqR K N).mul (a 0) (lin K u N)) (sumL K N (fun i => a (i + 1)) L))
      = (sqR K N).add ((sqR K N).mul (Ex K N x (a 0)) (lin K u N)) (sumL K N (fun i => Ex K N x (a (i + 1))) L)
    rw [Ex_add, Ex_mul, Ex_lin0 N x hx u (h u (List.Mem.head L)),
      Ex_sumL N x hx L (fun i => a (i + 1)) (fun v hv => h v (List.Mem.tail u hv))]

theorem Dx_sumL (N x : Nat) (hx : x < N) : ∀ (L : List (Nat → R)) (a : Nat → Sq R N), (∀ v, v ∈ L → v x = K.zero) →
    Dx K N x (sumL K N a L) = sumL K N (fun i => Dx K N x (a i)) L
  | [], _, _ => LibAccSqZero.Dx_zero K N x
  | u :: L, a, h => by
    show Dx K N x ((sqR K N).add ((sqR K N).mul (a 0) (lin K u N)) (sumL K N (fun i => a (i + 1)) L))
      = (sqR K N).add ((sqR K N).mul (Dx K N x (a 0)) (lin K u N)) (sumL K N (fun i => Dx K N x (a (i + 1))) L)
    rw [Dx_add, Dx_mul, Ex_lin0 N x hx u (h u (List.Mem.head L)), Dx_lin0 N x hx u (h u (List.Mem.head L)),
      Dx_sumL N x hx L (fun i => a (i + 1)) (fun v hv => h v (List.Mem.tail u hv))]
    let A := sqR K N
    show A.add (A.add (A.mul (Dx K N x (a 0)) (lin K u N)) (A.mul A.zero (Ex K N x (a 0)))) _ = _
    rw [show A.add (A.mul (Dx K N x (a 0)) (lin K u N)) (A.mul A.zero (Ex K N x (a 0))) = A.mul (Dx K N x (a 0)) (lin K u N) by lib_ring]

theorem hi_IG (N : Nat) (L : List (Nat → R)) (h : Sq R N) (hI : IG (K := K) N L h) : Hi K N h 1 := by
  obtain ⟨a, ha⟩ := ig_sum N L h hI
  rw [ha]; exact hi_sumL N 0 L a (fun i => hi_any0 K N (a i))

theorem ig_deg0 (N : Nat) (L : List (Nat → R)) (h : Sq R N) (hI : IG (K := K) N L h) (hd : degLe K N h 0) :
    h = (sqR K N).zero := low_zero K N h 0 hd (hi_IG N L h hI)

/-- **The paper's (2).** -/
theorem step2 (N x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (un : Nat → R) (hun : un x = K.zero)
    (Vs : List (Nat → R)) (hV : ∀ v, v ∈ Vs → v x = K.zero) (g : Sq R N) (hg : Dx K N x g = (sqR K N).zero)
    (c0 : Sq R N) (c : Nat → Sq R N)
    (he : (sqR K N).mul g (lin K un N) = (sqR K N).add ((sqR K N).mul c0 (lin K w0 N)) (sumL K N c Vs)) :
    (sqR K N).add ((sqR K N).mul g (lin K un N))
      ((sqR K N).mul (Dx K N x c0) ((sqR K N).mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N)))
    = sumL K N (fun i => (sqR K N).add (Ex K N x (c i)) ((sqR K N).neg ((sqR K N).mul (lin K (zeroAt K w0 x) N) (Dx K N x (c i))))) Vs := by
  let A := sqR K N
  let u1 := lin K (zeroAt K w0 x) N
  have hEL : Ex K N x (lin K w0 N) = u1 := Ex_lin K N x w0 hx
  have hDL : Dx K N x (lin K w0 N) = A.one := by rw [Dx_lin K N x w0 hx, hw, ← one_eq0]
  have hDP : Dx K N x (A.mul g (lin K un N)) = A.zero := by
    rw [Dx_mul, hg, Dx_lin0 N x hx un hun]
    show A.add (A.mul A.zero _) (A.mul A.zero _) = A.zero; lib_ring
  have hEP : Ex K N x (A.mul g (lin K un N)) = A.mul g (lin K un N) := Ex_of_Dx0 N x hx _ hDP
  have e1 : A.mul g (lin K un N) = A.add (A.mul (Ex K N x c0) u1) (sumL K N (fun i => Ex K N x (c i)) Vs) := by
    have q := congrArg (Ex K N x) he
    rw [hEP, Ex_add, Ex_mul, hEL, Ex_sumL N x hx Vs c hV] at q
    exact q
  have e2 : A.zero = A.add (A.add (A.mul (Dx K N x c0) u1) (A.mul A.one (Ex K N x c0))) (sumL K N (fun i => Dx K N x (c i)) Vs) := by
    have q := congrArg (Dx K N x) he
    rw [hDP, Dx_add, Dx_mul, hEL, hDL, Dx_sumL N x hx Vs c hV] at q
    exact q
  have q1 := sumL_mul (K := K) N u1 Vs (fun i => Dx K N x (c i))
  have q2 := sumL_neg (K := K) N Vs (fun i => A.mul u1 (Dx K N x (c i)))
  have q3 := sumL_add (K := K) N Vs (fun i => Ex K N x (c i)) (fun i => A.neg (A.mul u1 (Dx K N x (c i))))
  show A.add (A.mul g (lin K un N)) (A.mul (Dx K N x c0) (A.mul u1 u1)) = sumL K N (fun i => A.add (Ex K N x (c i)) (A.neg (A.mul u1 (Dx K N x (c i))))) Vs
  rw [← q3, ← q2, ← q1, e1]
  have e3 : A.add (A.add (A.mul (Ex K N x c0) u1) (sumL K N (fun i => Ex K N x (c i)) Vs)) (A.mul (Dx K N x c0) (A.mul u1 u1))
      = A.add (A.add (sumL K N (fun i => Ex K N x (c i)) Vs) (A.neg (A.mul u1 (sumL K N (fun i => Dx K N x (c i)) Vs))))
          (A.mul u1 (A.add (A.add (A.mul (Dx K N x c0) u1) (A.mul A.one (Ex K N x c0))) (sumL K N (fun i => Dx K N x (c i)) Vs))) := by
    lib_ring
  rw [e3, ← e2]; lib_ring

theorem indep_swap (N : Nat) (a b : Nat → R) (L : List (Nat → R)) (h : Indep K N (a :: b :: L)) : Indep K N (b :: a :: L) := by
  intro c hc i hi
  let c' : Nat → R := fun i => Nat.casesOn (motive := fun _ => R) i (c 1) (fun i => Nat.casesOn (motive := fun _ => R) i (c 0) (fun i => c (i + 2)))
  have hc' : ∀ j, j < N → lcF K (a :: b :: L) c' j = K.zero := by
    intro j hj
    have q := hc j hj
    show K.add (K.mul (c 1) (a j)) (K.add (K.mul (c 0) (b j)) (lcF K L (fun i => c (i + 2)) j)) = K.zero
    have e : K.add (K.mul (c 1) (a j)) (K.add (K.mul (c 0) (b j)) (lcF K L (fun i => c (i + 2)) j))
        = K.add (K.mul (c 0) (b j)) (K.add (K.mul (c 1) (a j)) (lcF K L (fun i => c (i + 2)) j)) := by lib_ring
    rw [e]; exact q
  have hl : (b :: a :: L).length = (a :: b :: L).length := rfl
  match i, hi with
  | 0, _ => exact h c' hc' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  | 1, _ => exact h c' hc' 0 (Nat.zero_lt_succ _)
  | i + 2, hi2 => exact h c' hc' (i + 2) hi2

theorem ms_le (F : Fld K) (N : Nat) (a a' : Nat → Nat) (U : List (Nat → R)) (hm : MS F N a U)
    (h : ∀ i, 1 ≤ i → a' i ≤ a i) : MS F N a' U :=
  fun W hi hW hl => Nat.le_trans (h _ hl) (hm W hi hW hl)

/-- Forms of span(B) kill PS B after any multiplier. -/
theorem kill_tail (F : Fld K) (N : Nat) (B : List (Nat → R)) (Q : Sq R N) :
    ∀ v, v ∈ B → (sqR K N).mul (lin K v N) ((sqR K N).mul Q (PS K N B)) = (sqR K N).zero := by
  intro v hv
  let A := sqR K N
  rw [show A.mul (lin K v N) (A.mul Q (PS K N B)) = A.mul Q (A.mul (PS K N B) (lin K v N)) by lib_ring,
    ps_kill K F N B v (InSp.gen v hv)]
  show A.mul Q A.zero = A.zero; lib_ring

end LibAccStep2

#print axioms LibAccStep2.Ex_sumL
#print axioms LibAccStep2.Dx_sumL
#print axioms LibAccStep2.hi_IG
#print axioms LibAccStep2.ig_deg0
#print axioms LibAccStep2.step2
#print axioms LibAccStep2.indep_swap
#print axioms LibAccStep2.ms_le
#print axioms LibAccStep2.kill_tail
