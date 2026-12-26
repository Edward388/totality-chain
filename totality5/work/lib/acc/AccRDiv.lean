/-
  lib/acc/AccRDiv.lean — T46 shared library, P vs NP cell 5' (round 591, Yu ladder Y4i). Division by a linear form
  u = u1 + x (normalized at the variable x) in K[x]/(x_i^2), as in Yu's proof of Theorem 7: the remainder
  Rd f = E_x f - (D_x f) u1 has D_x (Rd f) = 0, degree at most deg f, and f = Rd f + (D_x f) u (rd_split).
  Products of squares of forms vanishing at x are constants for D_x and E_x (Dx_PS, Ex_PS), and the derivative
  identity: if D_x g = 0 and g u^2 P = 0 then g u1 P = 0 (dx_key, characteristic 3).
    Dx_Ex, Dx_Dx, Dx_neg, Ex_of_Dx0, Rd, rd_split, Dx_rd, degLe_rd, rd_ker, Dx_lin0, Ex_lin0, Dx_PS, Ex_PS, dx_key
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccExU
namespace LibAccRDiv
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst var Ex Dx Ex_zero Dx_zero Ex_add Dx_add Ex_mul Dx_mul split var_sq beq_self')
open LibAccTopDeg (degLe degLe_zero degLe_add)
open LibAccALMTop (lin degLe_lin one_eq0 degLe_neg)
open LibAccThm5Lin (zeroAt lin_congr cst_zero Ex_cst Dx_cst Ex_lin Dx_lin three_sq degLe_mul0 Dx_deg0 degLe_Dx degLe_Ex
  zero_mul0 Fld)
open LibAccThm5 (setup)
open LibAccQG (PS)

variable {R : Type} {K : CRing R}

theorem Dx_Ex : ∀ n i (f : Sq R n), Dx K n i (Ex K n i f) = (sqR K n).zero
  | 0, _, _ => rfl
  | n + 1, i, f => by
    cases h : Nat.beq i n
    · have e1 : Ex K (n + 1) i f = (Ex K n i f.1, Ex K n i f.2) := by
        show cond (Nat.beq i n) _ _ = _; rw [h]; rfl
      rw [e1]
      show cond (Nat.beq i n) ((Ex K n i f.2), (sqR K n).zero) (Dx K n i (Ex K n i f.1), Dx K n i (Ex K n i f.2)) = ((sqR K n).zero, (sqR K n).zero)
      rw [h, Dx_Ex n i f.1, Dx_Ex n i f.2]; rfl
    · have e1 : Ex K (n + 1) i f = (f.1, (sqR K n).zero) := by
        show cond (Nat.beq i n) _ _ = _; rw [h]; rfl
      rw [e1]
      show cond (Nat.beq i n) ((sqR K n).zero, (sqR K n).zero) (Dx K n i f.1, Dx K n i (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero)
      rw [h]; rfl

theorem Dx_Dx : ∀ n i (f : Sq R n), Dx K n i (Dx K n i f) = (sqR K n).zero
  | 0, _, _ => rfl
  | n + 1, i, f => by
    cases h : Nat.beq i n
    · have e1 : Dx K (n + 1) i f = (Dx K n i f.1, Dx K n i f.2) := by
        show cond (Nat.beq i n) _ _ = _; rw [h]; rfl
      rw [e1]
      show cond (Nat.beq i n) ((Dx K n i f.2), (sqR K n).zero) (Dx K n i (Dx K n i f.1), Dx K n i (Dx K n i f.2)) = ((sqR K n).zero, (sqR K n).zero)
      rw [h, Dx_Dx n i f.1, Dx_Dx n i f.2]; rfl
    · have e1 : Dx K (n + 1) i f = (f.2, (sqR K n).zero) := by
        show cond (Nat.beq i n) _ _ = _; rw [h]; rfl
      rw [e1]
      show cond (Nat.beq i n) ((sqR K n).zero, (sqR K n).zero) (Dx K n i f.2, Dx K n i (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero)
      rw [h]; rfl

theorem Dx_neg (n i : Nat) (f : Sq R n) : Dx K n i ((sqR K n).neg f) = (sqR K n).neg (Dx K n i f) := by
  let A := sqR K n
  have h0 : A.add (Dx K n i f) (Dx K n i (A.neg f)) = A.zero := by
    rw [← Dx_add, show A.add f (A.neg f) = A.zero by lib_ring]; exact Dx_zero K n i
  have e : Dx K n i (A.neg f) = A.add (A.add (Dx K n i f) (Dx K n i (A.neg f))) (A.neg (Dx K n i f)) := by lib_ring
  rw [h0] at e; rw [e]; lib_ring

theorem Ex_of_Dx0 (n x : Nat) (hx : x < n) (f : Sq R n) (h : Dx K n x f = (sqR K n).zero) : Ex K n x f = f := by
  have s := split K n x hx f
  rw [h] at s
  refine Eq.trans ?_ s.symm
  let A := sqR K n; show Ex K n x f = A.add (Ex K n x f) (A.mul (var K n x) A.zero); lib_ring

/-- Remainder of division by u = u1 + x. -/
def Rd (K : CRing R) (N x : Nat) (w0 : Nat → R) (f : Sq R N) : Sq R N :=
  (sqR K N).add (Ex K N x f) ((sqR K N).neg ((sqR K N).mul (Dx K N x f) (lin K (zeroAt K w0 x) N)))

theorem rd_split (N x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (f : Sq R N) :
    f = (sqR K N).add (Rd K N x w0 f) ((sqR K N).mul (Dx K N x f) (lin K w0 N)) := by
  have s := split K N x hx f
  rw [(setup N w0 x hx hw).1]
  refine s.trans ?_
  let A := sqR K N
  show A.add (Ex K N x f) (A.mul (var K N x) (Dx K N x f)) = A.add (A.add (Ex K N x f) (A.neg (A.mul (Dx K N x f) (lin K (zeroAt K w0 x) N))))
    (A.mul (Dx K N x f) (A.add (lin K (zeroAt K w0 x) N) (var K N x)))
  lib_ring

theorem Dx_rd (N x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (f : Sq R N) : Dx K N x (Rd K N x w0 f) = (sqR K N).zero := by
  have st := setup N w0 x hx hw
  show Dx K N x ((sqR K N).add _ _) = _
  rw [Dx_add, Dx_neg, Dx_mul, Dx_Ex, Dx_Dx, st.2.2]
  let A := sqR K N; show A.add A.zero (A.neg (A.add (A.mul A.zero _) (A.mul A.zero _))) = A.zero; lib_ring

theorem degLe_rd (N x : Nat) (w0 : Nat → R) (f : Sq R N) : ∀ k, degLe K N f k → degLe K N (Rd K N x w0 f) k
  | 0, h => by
    have e := Dx_deg0 K N x f h
    show degLe K N ((sqR K N).add _ ((sqR K N).neg ((sqR K N).mul (Dx K N x f) _))) 0
    rw [e, zero_mul0]
    exact degLe_add K N _ _ 0 (degLe_Ex K N x f 0 h) (degLe_neg K N _ 0 (degLe_zero K N 0))
  | k + 1, h =>
    degLe_add K N _ _ _ (degLe_Ex K N x f _ h) (degLe_neg K N _ _ (degLe_mul0 K N _ _ k 1 (degLe_Dx K N x f k h) (degLe_lin K _ N)))

theorem rd_ker (N x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (f Q : Sq R N)
    (hf : (sqR K N).mul f Q = (sqR K N).zero) (hu : (sqR K N).mul (lin K w0 N) Q = (sqR K N).zero) :
    (sqR K N).mul (Rd K N x w0 f) Q = (sqR K N).zero := by
  have s := rd_split N x hx w0 hw f
  let A := sqR K N
  have e : A.mul (Rd K N x w0 f) Q = A.add (A.mul f Q) (A.neg (A.mul (Dx K N x f) (A.mul (lin K w0 N) Q))) := by
    have e2 : A.mul (Rd K N x w0 f) Q = A.mul (A.add (A.add (Rd K N x w0 f) (A.mul (Dx K N x f) (lin K w0 N))) (A.neg (A.mul (Dx K N x f) (lin K w0 N)))) Q := by lib_ring
    rw [e2, ← s]; lib_ring
  rw [e, hf, hu]; show A.add A.zero (A.neg (A.mul (Dx K N x f) A.zero)) = A.zero; lib_ring

theorem Dx_lin0 (N x : Nat) (hx : x < N) (u : Nat → R) (hu : u x = K.zero) : Dx K N x (lin K u N) = (sqR K N).zero := by
  rw [Dx_lin K N x u hx, hu]; exact cst_zero K N

theorem Ex_lin0 (N x : Nat) (hx : x < N) (u : Nat → R) (hu : u x = K.zero) : Ex K N x (lin K u N) = lin K u N := by
  rw [Ex_lin K N x u hx]
  exact lin_congr K N _ _ (fun i _ => by
    show cond (Nat.beq i x) K.zero (u i) = u i
    cases h : Nat.beq i x
    · rfl
    · rw [Nat.eq_of_beq_eq_true h, hu]; rfl)

theorem Dx_PS (N x : Nat) (hx : x < N) : ∀ (Us : List (Nat → R)), (∀ v, v ∈ Us → v x = K.zero) →
    Dx K N x (PS K N Us) = (sqR K N).zero
  | [], _ => by show Dx K N x (sqR K N).one = _; rw [one_eq0]; exact Dx_cst K N x K.one
  | u :: Us, h => by
    show Dx K N x ((sqR K N).mul ((sqR K N).mul (lin K u N) (lin K u N)) (PS K N Us)) = _
    rw [Dx_mul, Dx_mul, Dx_lin0 N x hx u (h u (List.Mem.head Us)), Dx_PS N x hx Us (fun v hv => h v (List.Mem.tail u hv))]
    let A := sqR K N
    show A.add (A.mul (A.add (A.mul A.zero _) (A.mul A.zero _)) _) (A.mul A.zero _) = A.zero; lib_ring

theorem Ex_PS (N x : Nat) (hx : x < N) : ∀ (Us : List (Nat → R)), (∀ v, v ∈ Us → v x = K.zero) →
    Ex K N x (PS K N Us) = PS K N Us
  | [], _ => by show Ex K N x (sqR K N).one = (sqR K N).one; rw [one_eq0]; exact Ex_cst K N x K.one
  | u :: Us, h => by
    show Ex K N x ((sqR K N).mul ((sqR K N).mul (lin K u N) (lin K u N)) (PS K N Us)) = _
    rw [Ex_mul, Ex_mul, Ex_lin0 N x hx u (h u (List.Mem.head Us)), Ex_PS N x hx Us (fun v hv => h v (List.Mem.tail u hv))]
    rfl

/-- **Derivative identity**: D_x g = 0 and g u^2 P = 0 give g u1 P = 0 (characteristic 3). -/
theorem dx_key (F : Fld K) (N x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (Us : List (Nat → R))
    (hU : ∀ v, v ∈ Us → v x = K.zero) (g : Sq R N) (hg : Dx K N x g = (sqR K N).zero)
    (h : (sqR K N).mul g (PS K N (w0 :: Us)) = (sqR K N).zero) :
    (sqR K N).mul ((sqR K N).mul g (lin K (zeroAt K w0 x) N)) (PS K N Us) = (sqR K N).zero := by
  let A := sqR K N
  let u1 := lin K (zeroAt K w0 x) N
  let P := PS K N Us
  have d := congrArg (Dx K N x) h
  rw [Dx_zero] at d
  have eW : Ex K N x (lin K w0 N) = u1 := by rw [Ex_lin K N x w0 hx]
  have dW : Dx K N x (lin K w0 N) = A.one := by rw [Dx_lin K N x w0 hx, hw, one_eq0]
  have q : PS K N (w0 :: Us) = A.mul (A.mul (lin K w0 N) (lin K w0 N)) P := rfl
  rw [q, Dx_mul, Dx_mul, Dx_mul, hg, eW, dW, Dx_PS N x hx Us hU, Ex_PS N x hx Us hU, Ex_of_Dx0 N x hx g hg] at d
  have t : A.add (A.mul (A.mul g u1) P) (A.mul (A.mul g u1) P) = A.zero := by
    rw [← d]; lib_ring
  have th := three_sq K F.three' N (A.mul (A.mul g u1) P)
  rw [t] at th
  refine Eq.trans ?_ th
  show A.mul (A.mul g u1) P = A.add (A.mul (A.mul g u1) P) A.zero; lib_ring

end LibAccRDiv

#print axioms LibAccRDiv.Dx_Ex
#print axioms LibAccRDiv.Dx_Dx
#print axioms LibAccRDiv.Dx_neg
#print axioms LibAccRDiv.Ex_of_Dx0
#print axioms LibAccRDiv.Rd
#print axioms LibAccRDiv.rd_split
#print axioms LibAccRDiv.Dx_rd
#print axioms LibAccRDiv.degLe_rd
#print axioms LibAccRDiv.rd_ker
#print axioms LibAccRDiv.Dx_lin0
#print axioms LibAccRDiv.Ex_lin0
#print axioms LibAccRDiv.Dx_PS
#print axioms LibAccRDiv.Ex_PS
#print axioms LibAccRDiv.dx_key
