/-
  ym/ObsRefl — T45, CL3, local observables, step 11, kernel level: reflection positivity of the trace with insertions.
  P and R are symmetric kernels on slices of S links and W any kernel (the insertion of an observable on some time steps, not symmetric in
  general); the transposed kernel Tp W of ym/LocIns is the insertion of the reflected observable.
    tp_cmp     the transpose of a composition is the composition of the transposes in the other order
    sq_tr      tr (Tp B ∘ B) = ∫ B² ≥ 0
    rp_tr      **tr (Tp W ∘ (P ∘ P) ∘ W ∘ (R ∘ R)) ≥ 0**
    rp_kp      the same with the powers V^(2 n + 2) and V^(2 n' + 2) of a symmetric step kernel V
    pc_add     the product of the kernels of the times 0, ..., m + 1 + n is the composition of the two parts;  pc_kp  for equal kernels
    rev_ch     **when W j (x, y) = a j (x) B j (x, y) with B j symmetric, Tp (W 0 ∘ ... ∘ W m) ∘ U = B m ∘ a m B (m−1) ∘ ... ∘ a 1 B 0 ∘ a 0 U**:
               a function of the slice at the time j goes to the time m + 1 − j, a function of the step j to the step m − j
  The positivity of V itself is not used: the number of free steps between the insertion and its reflection is even.
  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.MultiIns

namespace ObsRefl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer
open StepPair (tr_two tr_cyc)
open LocIns (Tp tp_val)
open MultiIns (Pc)

theorem sqq (x : Q) : ratO.le ratR.zero (ratR.mul x x) := by
  cases ratO.le_total ratR.zero x with
  | inl h => exact ratO.mul_nonneg _ _ h h
  | inr h =>
    have n : ratO.le ratR.zero (ratR.neg x) := by
      have a := UVRec.to_sub ratR ratO _ _ h
      rw [show ratR.add ratR.zero (ratR.neg x) = ratR.neg x from by lib_ring] at a
      exact a
    have m := ratO.mul_nonneg _ _ n n
    rw [show ratR.mul (ratR.neg x) (ratR.neg x) = ratR.mul x x from by lib_ring] at m
    exact m

section
variable (S : Nat)

theorem ve_tr (A B C : MP) (h1 : VE S A B) (h2 : VE S B C) : VE S A C := fun x y hx hy ux uy => (h1 x y hx hy ux uy).trans (h2 x y hx hy ux uy)

theorem ve_sm (A B : MP) (h : VE S A B) : VE S B A := fun x y hx hy ux uy => (h x y hx hy ux uy).symm

theorem tp_cmp (A B : MP) : VE S (Tp S (cmp S A B)) (cmp S (Tp S B) (Tp S A)) := fun x y hx hy _ _ => by
  rw [tp_val S _ x y hx hy]
  refine iL_ext S _ _ _ _ (fun z hz _ => ?_)
  rw [cmp_in S A B z y x hz hy hx, cmp_in S (Tp S B) (Tp S A) z x y hz hx hy, tp_val S B x z hx hz, tp_val S A z y hz hy]
  exact ratR.mul_comm _ _

theorem tp_sy (P : MP) (hP : Sy S P) : VE S (Tp S P) P := fun x y hx hy ux uy => (tp_val S P x y hx hy).trans (hP y x hy hx uy ux)

theorem sq_tr (B : MP) : ratO.le ratR.zero (tr S (cmp S (Tp S B) B)) := by
  rw [tr_two]
  refine int_pos (S + S) _ (fun c hc uc => ?_)
  obtain ⟨z, x, e, hz, hx, _, _⟩ := split S S c hc uc
  have p : evC SU2.N (pk S 2 1 0 (Tp S B)) (cat [z, x]) = evC SU2.N B (cat [z, x]) :=
    (tp_val S (Tp S B) z x hz hx).trans (tp_val S B x z hx hz)
  rw [e, OpPow.evm, OpPow.ecat z x, p]
  exact sqq _

/-- **reflection positivity** -/
theorem rp_tr (P R W : MP) (hP : Sy S P) (hR : Sy S R) : ratO.le ratR.zero (tr S (cmp S (Tp S W) (cmp S (cmp S P P) (cmp S W (cmp S R R))))) := by
  have r := ve_refl S
  have a := sq_tr S (cmp S P (cmp S W R))
  -- the transpose of P W R
  have t : VE S (Tp S (cmp S P (cmp S W R))) (cmp S R (cmp S (Tp S W) P)) := by
    refine ve_tr S _ _ _ (tp_cmp S P (cmp S W R)) ?_
    refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (tp_cmp S W R) (tp_sy S P hP)) ?_
    refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (cmp_ext S _ _ _ _ (tp_sy S R hR) (r (Tp S W))) (r P)) ?_
    exact assoc S R (Tp S W) P
  have e1 : tr S (cmp S (Tp S (cmp S P (cmp S W R))) (cmp S P (cmp S W R))) = tr S (cmp S R (cmp S (cmp S (Tp S W) P) (cmp S P (cmp S W R)))) :=
    (tr_ext S _ _ (cmp_ext S _ _ _ _ t (r _))).trans (tr_ext S _ _ (assoc S R (cmp S (Tp S W) P) (cmp S P (cmp S W R))))
  -- the first R moves to the end
  have e2 : VE S (cmp S (cmp S (cmp S (Tp S W) P) (cmp S P (cmp S W R))) R) (cmp S (Tp S W) (cmp S (cmp S P P) (cmp S W (cmp S R R)))) := by
    refine ve_tr S _ _ _ (assoc S (cmp S (Tp S W) P) (cmp S P (cmp S W R)) R) ?_
    refine ve_tr S _ _ _ (assoc S (Tp S W) P (cmp S (cmp S P (cmp S W R)) R)) ?_
    refine cmp_ext S _ _ _ _ (r (Tp S W)) ?_
    have c1 : VE S (cmp S (cmp S P (cmp S W R)) R) (cmp S P (cmp S W (cmp S R R))) :=
      ve_tr S _ _ _ (assoc S P (cmp S W R) R) (cmp_ext S _ _ _ _ (r P) (assoc S W R R))
    exact ve_tr S _ _ _ (cmp_ext S _ _ _ _ (r P) c1) (ve_sm S _ _ (assoc S P P (cmp S W (cmp S R R))))
  rw [e1, tr_cyc S R, tr_ext S _ _ e2] at a
  exact a

/-- **the same with powers of the step kernel** -/
theorem rp_kp (V W : MP) (hV : Sy S V) (n n' : Nat) :
    ratO.le ratR.zero (tr S (cmp S (Tp S W) (cmp S (kp S V (n + n + 1)) (cmp S W (kp S V (n' + n' + 1)))))) := by
  have r := ve_refl S
  have h := fun k => ve_sm S _ _ (kp_add S V k k)
  have a := rp_tr S (kp S V n) (kp S V n') W (kp_sym S V hV n) (kp_sym S V hV n')
  rw [tr_ext S _ _ (cmp_ext S _ _ _ _ (r (Tp S W)) (cmp_ext S _ _ _ _ (h n) (cmp_ext S _ _ _ _ (r W) (h n'))))] at a
  exact a

/-! ## the reflection of a product over several times -/

theorem pc_ext : ∀ (m : Nat) (W W' : Nat → MP), (∀ j, j ≤ m → VE S (W j) (W' j)) → VE S (Pc S W m) (Pc S W' m)
  | 0, _, _, h => h 0 (Nat.le_refl 0)
  | m + 1, W, W', h => cmp_ext S _ _ _ _ (h 0 (Nat.zero_le _)) (pc_ext m (fun j => W (j + 1)) (fun j => W' (j + 1)) (fun j hj => h (j + 1) (Nat.succ_le_succ hj)))

theorem pc_add : ∀ (m n : Nat) (W : Nat → MP), VE S (Pc S W (m + 1 + n)) (cmp S (Pc S W m) (Pc S (fun j => W (m + 1 + j)) n))
  | 0, n, W => by
    rw [show 0 + 1 + n = n + 1 by lib_nat]
    exact cmp_ext S _ _ _ _ (ve_refl S (W 0)) (pc_ext S n _ _ (fun j _ => by
      rw [show 0 + 1 + j = j + 1 by lib_nat]
      exact ve_refl S _))
  | m + 1, n, W => by
    rw [show m + 1 + 1 + n = m + 1 + n + 1 by lib_nat]
    have h := pc_add m n (fun j => W (j + 1))
    have e : ∀ k, VE S (Pc S (fun j => W (m + 1 + j + 1)) k) (Pc S (fun j => W (m + 1 + 1 + j)) k) := fun k =>
      pc_ext S k _ _ (fun j _ => by
        rw [show m + 1 + j + 1 = m + 1 + 1 + j by lib_nat]
        exact ve_refl S _)
    refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_refl S (W 0)) (ve_tr S _ _ _ h (cmp_ext S _ _ _ _ (ve_refl S _) (e n)))) ?_
    exact ve_sm S _ _ (assoc S (W 0) (Pc S (fun j => W (j + 1)) m) (Pc S (fun j => W (m + 1 + 1 + j)) n))

theorem pc_kp (V : MP) : ∀ (m : Nat) (W : Nat → MP), (∀ j, j ≤ m → VE S (W j) V) → VE S (Pc S W m) (kp S V m)
  | 0, _, h => h 0 (Nat.le_refl 0)
  | m + 1, W, h => by
    have a := kp_add S V m 0
    rw [show 0 + m + 1 = m + 1 by lib_nat] at a
    exact ve_tr S _ _ _ (cmp_ext S _ _ _ _ (h 0 (Nat.zero_le _)) (pc_kp V m (fun j => W (j + 1)) (fun j hj => h (j + 1) (Nat.succ_le_succ hj)))) (ve_sm S _ _ a)

/-- the kernel K is the kernel B times the function a of the first slice -/
def AV (a : Cf → Q) (B K : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → evC SU2.N K (cat [x, y]) = ratR.mul (a x) (evC SU2.N B (cat [x, y]))

/-- one step: a function of the slice moves to the next kernel -/
theorem rev_one (a : Cf → Q) (B W U U' : MP) (hB : Sy S B) (hW : AV S a B W) (hU : AV S a U U') : VE S (cmp S (Tp S W) U) (cmp S B U') := fun x y hx hy ux uy =>
  iL_ext S _ _ _ _ (fun z hz uz => by
    rw [cmp_in S (Tp S W) U z x y hz hx hy, cmp_in S B U' z x y hz hx hy, tp_val S W x z hx hz, hW z x hz hx uz ux, hU z y hz hy uz uy, hB z x hz hx uz ux]
    generalize a z = p
    generalize evC SU2.N B (cat [x, z]) = q
    generalize evC SU2.N U (cat [z, y]) = r
    lib_ring)

/-- **the transpose of the product over the times 0, ..., m, composed with U** -/
theorem rev_ch : ∀ (m : Nat) (a : Nat → Cf → Q) (B W W' : Nat → MP) (U : MP), (∀ j, j ≤ m → Sy S (B j)) → (∀ j, j ≤ m → AV S (a j) (B j) (W j)) →
    VE S (B m) (W' 0) → (∀ i j, i + j = m → 0 < i → AV S (a (j + 1)) (B j) (W' i)) → AV S (a 0) U (W' (m + 1)) →
    VE S (cmp S (Tp S (Pc S W m)) U) (Pc S W' (m + 1))
  | 0, a, B, W, W', U, hB, hW, h0, _, hU => by
    refine ve_tr S _ _ _ (rev_one S (a 0) (B 0) (W 0) U (W' 1) (hB 0 (Nat.le_refl 0)) (hW 0 (Nat.le_refl 0)) hU) ?_
    exact cmp_ext S _ _ _ _ h0 (ve_refl S _)
  | m + 1, a, B, W, W', U, hB, hW, h0, hi, hU => by
    have r := ve_refl S
    have ih := rev_ch m (fun j => a (j + 1)) (fun j => B (j + 1)) (fun j => W (j + 1)) W' (B 0) (fun j hj => hB (j + 1) (Nat.succ_le_succ hj)) (fun j hj => hW (j + 1) (Nat.succ_le_succ hj)) h0
      (fun i j e h => hi i (j + 1) (by rw [← e]; lib_nat) h) (hi (m + 1) 0 rfl (Nat.succ_pos m))
    have o := rev_one S (a 0) (B 0) (W 0) U (W' (m + 1 + 1)) (hB 0 (Nat.zero_le _)) (hW 0 (Nat.zero_le _)) hU
    refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (tp_cmp S (W 0) (Pc S (fun j => W (j + 1)) m)) (r U)) ?_
    refine ve_tr S _ _ _ (assoc S _ (Tp S (W 0)) U) ?_
    refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (r _) o) ?_
    refine ve_tr S _ _ _ (ve_sm S _ _ (assoc S _ (B 0) (W' (m + 1 + 1)))) ?_
    refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ ih (r _)) ?_
    exact ve_sm S _ _ (pc_add S (m + 1) 0 W')

end

end ObsRefl

#print axioms ObsRefl.tp_cmp
#print axioms ObsRefl.sq_tr
#print axioms ObsRefl.rp_tr
#print axioms ObsRefl.rp_kp
#print axioms ObsRefl.pc_add
#print axioms ObsRefl.pc_kp
#print axioms ObsRefl.rev_ch
