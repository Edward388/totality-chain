/-
  T330 piece 604. found/Pnp604 -- the parameters of the counting algorithm on the IMP-style trees:
  L m = floor(m / c) stars and D m = m - L m fixed places at every call (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3).

  The quotient grows by at most one per step (dv_step), so L and D are monotone (dv_le_of,
  Dc_le_of), and so is the branching bound Bk (bk_le_of). WQ k c t m is the work bound of
  Pnp603: WQ 0 m = 2 Bk k m and WQ (t+1) m = Pnp533.wbP t m with L = dv c and D = Dc c; it is
  monotone (WQ_mono) and satisfies 2 * 2^(D m) * WQ t (L m) <= WQ (t+1) m (WQ_step). If
  64 q (k+1) + 1 <= c, then 64 q (k+1) L m <= D m at every m (hdQ), the condition of
  Pnp603.work_leQ.
    * WQ;
    * dv_step, dv_mono, dv_le_of, r1, Dc_mono, Dc_le_of, bk_step, bk_mono, bk_le_of, wbP_mono, WQ_mono,
      WQ_step, r64, r65, hdQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp603
import found.Pnp536

namespace Found.Pnp604

open Found.Pnp333 (Bk Wk sumL initL)
open Found.Pnp533 (wbP)
open Found.Pnp535 (dm dmStep dv dv_le)
open Found.Pnp536 (Dc ld_sum)
open Found.Pnp589 (pow_mono)

theorem dv_step (c n : Nat) : dv c (n + 1) = dv c n \/ dv c (n + 1) = dv c n + 1 := by
  show (dmStep (dm c n) (Nat.beq ((dm c n).2 + 1) c)).1 = (dm c n).1 \/
    (dmStep (dm c n) (Nat.beq ((dm c n).2 + 1) c)).1 = (dm c n).1 + 1
  cases Nat.beq ((dm c n).2 + 1) c with
  | true => exact Or.inr rfl
  | false => exact Or.inl rfl

theorem dv_mono (c n : Nat) : forall j : Nat, dv c n <= dv c (n + j)
  | 0 => Nat.le_refl _
  | j + 1 => by
    show dv c n <= dv c (n + j + 1)
    cases dv_step c (n + j) with
    | inl e => rw [e]; exact dv_mono c n j
    | inr e => rw [e]; exact Nat.le_succ_of_le (dv_mono c n j)

theorem dv_le_of (c m m' : Nat) (h : m <= m') : dv c m <= dv c m' := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  rw [← hj]
  exact dv_mono c m j

theorem r1 (a b : Nat) : a + 1 + b = a + b + 1 := by lib_nat

theorem Dc_mono (c : Nat) (hc : 1 <= c) (n : Nat) : forall j : Nat, Dc c n <= Dc c (n + j)
  | 0 => Nat.le_refl _
  | j + 1 => by
    show Dc c n <= Dc c (n + j + 1)
    refine Nat.le_trans (Dc_mono c hc n j) ?_
    have s0 := ld_sum c hc (n + j)
    have s1 := ld_sum c hc (n + j + 1)
    cases dv_step c (n + j) with
    | inl e =>
      rw [e] at s1
      refine Found.Owf3.add_cancel_le (dv c (n + j)) _ _ ?_
      rw [s0, s1]
      exact Nat.le_succ _
    | inr e =>
      rw [e] at s1
      refine Found.Owf3.add_cancel_le (dv c (n + j) + 1) _ _ ?_
      rw [r1, s0, s1]
      exact Nat.le_refl _

theorem Dc_le_of (c : Nat) (hc : 1 <= c) (m m' : Nat) (h : m <= m') : Dc c m <= Dc c m' := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  rw [← hj]
  exact Dc_mono c hc m j

theorem bk_step (k m : Nat) : Bk k m <= Bk k (m + 1) := by
  show 1 + sumL (Wk k m) <= 1 + sumL ((1 + sumL (Wk k m)) :: initL (Wk k m))
  show 1 + sumL (Wk k m) <= 1 + ((1 + sumL (Wk k m)) + sumL (initL (Wk k m)))
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ 1)

theorem bk_mono (k m : Nat) : forall j : Nat, Bk k m <= Bk k (m + j)
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (bk_mono k m j) (bk_step k (m + j))

theorem bk_le_of (k m m' : Nat) (h : m <= m') : Bk k m <= Bk k m' := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  rw [← hj]
  exact bk_mono k m j

/-- The work bound: the branching base, then the levels of Pnp533.wbP. -/
def WQ (k c : Nat) : Nat -> Nat -> Nat
  | 0, m => Bk k m + Bk k m
  | t + 1, m => wbP k (dv c) (Dc c) t m

theorem wbP_mono (k c : Nat) (hc : 1 <= c) : forall (t m m' : Nat), m <= m' ->
    wbP k (dv c) (Dc c) t m <= wbP k (dv c) (Dc c) t m'
  | 0, m, m', h => Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (pow_mono 2 (Nat.le_succ 1) _ _ (Dc_le_of c hc m m' h)))
      (Nat.add_le_add (bk_le_of k _ _ (dv_le_of c m m' h)) (bk_le_of k _ _ (dv_le_of c m m' h)))
  | t + 1, m, m', h => Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (pow_mono 2 (Nat.le_succ 1) _ _ (Dc_le_of c hc m m' h)))
      (wbP_mono k c hc t _ _ (dv_le_of c m m' h))

theorem WQ_mono (k c : Nat) (hc : 1 <= c) : forall (t m m' : Nat), m <= m' -> WQ k c t m <= WQ k c t m'
  | 0, m, m', h => Nat.add_le_add (bk_le_of k m m' h) (bk_le_of k m m' h)
  | t + 1, m, m', h => wbP_mono k c hc t m m' h

theorem WQ_step (k c : Nat) : forall (t m : Nat), 2 * 2 ^ (Dc c m) * WQ k c t (dv c m) <= WQ k c (t + 1) m
  | 0, _ => Nat.le_refl _
  | _ + 1, _ => Nat.le_refl _

theorem r64 (q k l : Nat) : 2 * (q * ((k + 1) * 4 * 2) * 2 * (2 * l)) = 64 * q * (k + 1) * l := by lib_nat

theorem r65 (a l : Nat) : (a + 1) * l = l + a * l := by lib_nat

/-- With 64 q (k+1) + 1 <= c, the fixed places are many enough at every call. -/
theorem hdQ (q k c : Nat) (hc : 64 * q * (k + 1) + 1 <= c) (m : Nat) :
    2 * (q * ((k + 1) * 4 * 2) * 2 * (2 * dv c m)) <= Dc c m := by
  have hc1 : 1 <= c := Nat.le_trans (Nat.le_add_left 1 _) hc
  rw [r64]
  have h1 : (64 * q * (k + 1) + 1) * dv c m <= dv c m + Dc c m :=
    Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_trans (dv_le c hc1 m) (Nat.le_of_eq (ld_sum c hc1 m).symm))
  rw [r65] at h1
  exact Found.Owf3.add_cancel_le _ _ _ h1

end Found.Pnp604

#print axioms Found.Pnp604.dv_step
#print axioms Found.Pnp604.dv_mono
#print axioms Found.Pnp604.dv_le_of
#print axioms Found.Pnp604.r1
#print axioms Found.Pnp604.Dc_mono
#print axioms Found.Pnp604.Dc_le_of
#print axioms Found.Pnp604.bk_step
#print axioms Found.Pnp604.bk_mono
#print axioms Found.Pnp604.bk_le_of
#print axioms Found.Pnp604.wbP_mono
#print axioms Found.Pnp604.WQ_mono
#print axioms Found.Pnp604.WQ_step
#print axioms Found.Pnp604.r64
#print axioms Found.Pnp604.r65
#print axioms Found.Pnp604.hdQ
