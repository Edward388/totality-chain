/-
  stmt/clay/Pyth — T45C-b5a: C^2 + delta S^2 = 1 for the partial sums of exp(x X), with an explicit error.
  For X in the Lie algebra of SU(2) with |delta| ≤ 1 and a rational x with |x| ≤ 1, the partial sums
      A_N = sum_{a ≤ N} x^a p_a / a!,   B_N = sum_{a ≤ N} x^a q_a / a!      (X^a = p_a I + q_a X)
  satisfy |A_N^2 + delta B_N^2 − 1| ≤ 6 / N!   (pyth).
  Method: A_N^2 + delta B_N^2 is the box sum of F(a, b) = x^(a+b) p_(a+b) (−1)^a / (a! b!) (pair, by PQId (I));
  BoxTri.box_split cuts it into the diagonals k ≤ N, which sum to 1 (AltFact.alt_zero), and the corners
  cv2 F N (u+1) − cv2 F u (N+1), u < N (BoxTri.corner), each bounded by 1/(N! u!) through the closed form
  AltFact.partial_sum.  Lean 4 core only, no axioms.
-/
import stmt.clay.BoxTri
import stmt.clay.CosSin

namespace Open.YangMillsC.Pyth

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.AltFact Open.YangMillsC.PQId Open.YangMillsC.Cv2
  Open.YangMillsC.CoefT Open.YangMillsC.BoxTri Open.YangMillsC.CosSin Open.YangMillsC.SmoothSU2

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

/-- the terms of A_N and B_N -/
def al (X : LM) (x : Q) (a : Nat) : Q := qdiv (mulQ (qpow x a) (pq X a).1) (qN (factN a))
def be (X : LM) (x : Q) (a : Nat) : Q := qdiv (mulQ (qpow x a) (pq X a).2) (qN (factN a))

/-- the box summand -/
def Fp (X : LM) (x : Q) (a b : Nat) : Q := ratR.mul (ratR.mul (qpow x (a + b)) (pq X (a + b)).1) (ratR.mul (uF a) (vF b))

theorem qpow_add (x : Q) (a : Nat) : ∀ b, qpow x (a + b) = ratR.mul (qpow x a) (qpow x b)
  | 0 => by show qpow x a = ratR.mul (qpow x a) ratR.one; lib_ring
  | b + 1 => by
    show ratR.mul (qpow x (a + b)) x = ratR.mul (qpow x a) (ratR.mul (qpow x b) x)
    rw [qpow_add x a b]; lib_ring

theorem pair (X : LM) (x : Q) (a b : Nat) :
    ratR.add (ratR.mul (al X x a) (al X x b)) (ratR.mul (dl X) (ratR.mul (be X x a) (be X x b))) = Fp X x a b := by
  have h := (pq_ids X a b).1
  show ratR.add (ratR.mul (ratR.mul (ratR.mul (qpow x a) (pq X a).1) (vF a))
      (ratR.mul (ratR.mul (qpow x b) (pq X b).1) (vF b)))
    (ratR.mul (dl X) (ratR.mul (ratR.mul (ratR.mul (qpow x a) (pq X a).2) (vF a))
      (ratR.mul (ratR.mul (qpow x b) (pq X b).2) (vF b)))) =
    ratR.mul (ratR.mul (qpow x (a + b)) (pq X (a + b)).1) (ratR.mul (ratR.mul (sgn a) (vF a)) (vF b))
  rw [qpow_add]
  calc _ = ratR.mul (ratR.mul (ratR.mul (qpow x a) (qpow x b)) (ratR.mul (vF a) (vF b)))
        (ratR.add (ratR.mul (pq X a).1 (pq X b).1) (ratR.mul (dl X) (ratR.mul (pq X a).2 (pq X b).2))) := by lib_ring
    _ = _ := by rw [h]; lib_ring

/-! ## the box -/

theorem row (X : LM) (x : Q) (a : Nat) : ∀ M,
    ratR.add (ratR.mul (al X x a) (qsumR (al X x) M)) (ratR.mul (dl X) (ratR.mul (be X x a) (qsumR (be X x) M))) =
      qsumR (Fp X x a) M
  | 0 => by show ratR.add (ratR.mul (al X x a) ratR.zero) (ratR.mul (dl X) (ratR.mul (be X x a) ratR.zero)) = ratR.zero; lib_ring
  | M + 1 => by
    have h := row X x a M
    have p := pair X x a M
    show ratR.add (ratR.mul (al X x a) (ratR.add (qsumR (al X x) M) (al X x M)))
      (ratR.mul (dl X) (ratR.mul (be X x a) (ratR.add (qsumR (be X x) M) (be X x M)))) =
      ratR.add (qsumR (Fp X x a) M) (Fp X x a M)
    rw [← h, ← p]; lib_ring

theorem box_gen (X : LM) (x : Q) (M : Nat) : ∀ n,
    ratR.add (ratR.mul (qsumR (al X x) n) (qsumR (al X x) M))
      (ratR.mul (dl X) (ratR.mul (qsumR (be X x) n) (qsumR (be X x) M))) = qsumR (fun a => qsumR (Fp X x a) M) n
  | 0 => by
    show ratR.add (ratR.mul ratR.zero (qsumR (al X x) M)) (ratR.mul (dl X) (ratR.mul ratR.zero (qsumR (be X x) M))) =
      ratR.zero
    lib_ring
  | n + 1 => by
    have h := box_gen X x M n
    have r := row X x n M
    show ratR.add (ratR.mul (ratR.add (qsumR (al X x) n) (al X x n)) (qsumR (al X x) M))
      (ratR.mul (dl X) (ratR.mul (ratR.add (qsumR (be X x) n) (be X x n)) (qsumR (be X x) M))) =
      ratR.add (qsumR (fun a => qsumR (Fp X x a) M) n) (qsumR (Fp X x n) M)
    rw [← h, ← r]; lib_ring

/-! ## diagonals -/

theorem diag_form (X : LM) (x : Q) (i j : Nat) :
    cv2 (Fp X x) i j = ratR.mul (ratR.mul (qpow x (i + j)) (pq X (i + j)).1) (cv uF vF i j) := by
  rw [cv_eq, ← cv2_smul]
  apply cv2_congr
  intro a b hab
  show ratR.mul (ratR.mul (qpow x (a + b)) (pq X (a + b)).1) (ratR.mul (uF a) (vF b)) =
    ratR.mul (ratR.mul (qpow x (i + j)) (pq X (i + j)).1) (ratR.mul (uF a) (vF b))
  rw [hab]

theorem diag_one (X : LM) (x : Q) : ∀ n, qsumR (fun k => cv2 (Fp X x) k 0) (n + 1) = ratR.one
  | 0 => by
    show ratR.add ratR.zero (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul (ratR.mul ratR.one (vF 0)) (vF 0))) =
      ratR.one
    rw [vF_zero]; lib_ring
  | n + 1 => by
    show ratR.add (qsumR (fun k => cv2 (Fp X x) k 0) (n + 1)) (cv2 (Fp X x) (n + 1) 0) = ratR.one
    rw [diag_one X x n, diag_form, alt_zero]
    show ratR.add ratR.one (ratR.mul _ ratR.zero) = ratR.one; lib_ring

theorem diag_trunc_one (X : LM) (x : Q) (N : Nat) :
    qsumR (fun k => cv2 (trunc (Fp X x) N) k 0) (N + 1) = ratR.one := by
  rw [sum_congr_le (fun k => cv2 (trunc (Fp X x) N) k 0) (fun k => cv2 (Fp X x) k 0) N
    (fun k hk => diag_trunc (Fp X x) N k hk) (N + 1) (ble_refl N)]
  exact diag_one X x N

/-! ## bounds -/

theorem sgn_abs : ∀ i, Cl ratR.one (sgn i) ratR.zero
  | 0 => abs_one
  | i + 1 => abs_neg (sgn_abs i)

theorem one_le_qN (k : Nat) : Le ratR.one (qN (k + 1)) := by
  show ratPos.nn (sub ratR (qN (k + 1)) ratR.one)
  rw [qN_succ, show sub ratR (ratR.add (qN k) ratR.one) ratR.one = qN k by unfold sub; lib_ring]
  exact nn_qN k

theorem inv_abs (k : Nat) : Cl ratR.one (invQ (qN (k + 1))) ratR.zero := by
  have h := LibCRealInv.inv_le ratR ratPos ratOF (e := ratR.one) ⟨⟨1, rfl⟩, h10⟩ (one_le_qN k)
  have e1 : ratOF.inv ratR.one = ratR.one := rfl
  rw [e1] at h
  constructor
  · show ratPos.nn (sub ratR ratR.one (sub ratR (invQ (qN (k + 1))) ratR.zero))
    rw [show sub ratR (invQ (qN (k + 1))) ratR.zero = invQ (qN (k + 1)) by unfold sub; lib_ring]
    exact h.2
  · show ratPos.nn (sub ratR ratR.one (sub ratR ratR.zero (invQ (qN (k + 1)))))
    rw [show sub ratR ratR.one (sub ratR ratR.zero (invQ (qN (k + 1)))) = ratR.add ratR.one (invQ (qN (k + 1))) by
      unfold sub; lib_ring]
    exact ratPos.nn_add _ _ nn_one' h.1

theorem m1 (A : Q) : ratR.mul ratR.one A = A := by lib_ring

/-- one off-diagonal piece: |cv2 F i (j+1)| ≤ 1/(i! j!) -/
theorem cv2_bnd (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl ratR.one x ratR.zero) (i j : Nat) :
    Cl (ratR.mul (vF i) (vF j)) (cv2 (Fp X x) i (j + 1)) ratR.zero := by
  rw [diag_form, partial_sum]
  have hc := close_mul ratR ratPos ratOF h10 (pow_abs hx (i + (j + 1))) (pq_abs X hd (i + (j + 1))).1
  have hv : Cl (ratR.mul (vF i) (vF j)) (ratR.mul (vF i) (vF j)) ratR.zero :=
    abs_self (ratPos.nn_mul _ _ (nn_ifact i) (nn_ifact j))
  have h := close_mul ratR ratPos ratOF h10 hc
    (close_mul ratR ratPos ratOF h10 (sgn_abs i) (close_mul ratR ratPos ratOF h10 (inv_abs (i + j)) hv))
  rw [show ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul ratR.one (ratR.mul ratR.one (ratR.mul (vF i) (vF j)))) =
    ratR.mul (vF i) (vF j) by lib_ring] at h
  exact h

theorem lt_ex : ∀ u N : Nat, Nat.blt u N = true → ∃ m, N = u + m + 1
  | _, 0, h => Bool.noConfusion h
  | 0, N + 1, _ => ⟨N, by rw [Nat.zero_add]⟩
  | u + 1, N + 1, h => by
    obtain ⟨m, hm⟩ := lt_ex u N h
    exact ⟨m, by rw [hm, add_rc u m]⟩

/-- one corner: |cv2 (trunc F N) N (u+1)| ≤ 1/(N! u!) + 1/(u! N!) for u < N -/
theorem corner_bnd (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl ratR.one x ratR.zero) (N u : Nat)
    (hu : Nat.blt u N = true) :
    Cl (ratR.add (ratR.mul (vF N) (vF u)) (ratR.mul (vF u) (vF N))) (cv2 (trunc (Fp X x) N) N (0 + (u + 1)))
      ratR.zero := by
  obtain ⟨m, hm⟩ := lt_ex u N hu
  rw [Nat.zero_add (u + 1), hm]
  have c := corner (Fp X x) u m
  have h1 := cv2_bnd X hd hx (u + m + 1) u
  have h2 := cv2_bnd X hd hx u (u + m + 1)
  have h3 := close_add ratR ratPos h1 (close_neg ratR ratPos h2)
  have e1 : ratR.add (cv2 (Fp X x) (u + m + 1) (u + 1)) (ratR.neg (cv2 (Fp X x) u (u + m + 1 + 1))) =
      cv2 (trunc (Fp X x) (u + m + 1)) (u + m + 1) (u + 1) := by
    rw [← c]; lib_ring
  rw [e1, show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.zero by lib_ring] at h3
  exact h3

theorem sum_close_lt (f g w : Nat → Q) : ∀ m, (∀ e, Nat.blt e m = true → Cl (w e) (f e) (g e)) →
    Cl (qsumR w m) (qsumR f m) (qsumR g m)
  | 0, _ => close_refl ratR ratPos nn_zero' _
  | m + 1, h => close_add ratR ratPos (sum_close_lt f g w m (fun e he => h e (ble_succ (e + 1) m he)))
      (h m (ble_refl (m + 1)))

/-- **|A_N^2 + delta B_N^2 − 1| ≤ 6/N!** -/
theorem pyth (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl ratR.one x ratR.zero) (N : Nat) :
    Cl (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF N))
      (ratR.add (ratR.mul (qsumR (al X x) (N + 1)) (qsumR (al X x) (N + 1)))
        (ratR.mul (dl X) (ratR.mul (qsumR (be X x) (N + 1)) (qsumR (be X x) (N + 1))))) ratR.one := by
  rw [box_gen X x (N + 1) (N + 1)]
  have eb : qsumR (fun a => qsumR (Fp X x a) (N + 1)) (N + 1) = qsumR (fun a => R (Fp X x) a N) (N + 1) := rfl
  rw [eb, box_split, diag_trunc_one]
  have hc := sum_close_lt (fun u => cv2 (trunc (Fp X x) N) N (0 + (u + 1))) (fun _ => ratR.zero)
    (fun u => ratR.add (ratR.mul (vF N) (vF u)) (ratR.mul (vF u) (vF N))) N (fun u hu => corner_bnd X hd hx N u hu)
  have z : qsumR (fun _ => ratR.zero) N = ratR.zero := by
    have g : ∀ n, qsumR (fun _ => ratR.zero) n = ratR.zero := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => show ratR.add (qsumR (fun _ => ratR.zero) n) ratR.zero = ratR.zero; rw [ih]; lib_ring
    exact g N
  rw [z] at hc
  -- the weight: sum_{u<N} (vF N vF u + vF u vF N) = (sum vF u) (2 vF N) ≤ 3 (2 vF N)
  have ew : qsumR (fun u => ratR.add (ratR.mul (vF N) (vF u)) (ratR.mul (vF u) (vF N))) N =
      ratR.mul (qsumR (fun u => vF u) N) (ratR.mul (LibCauchy.two ratR) (vF N)) := by
    rw [← sum_mulr]
    have g : ∀ n, qsumR (fun u => ratR.add (ratR.mul (vF N) (vF u)) (ratR.mul (vF u) (vF N))) n =
        qsumR (fun u => ratR.mul (vF u) (ratR.mul (LibCauchy.two ratR) (vF N))) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show ratR.add (qsumR (fun u => ratR.add (ratR.mul (vF N) (vF u)) (ratR.mul (vF u) (vF N))) n)
          (ratR.add (ratR.mul (vF N) (vF n)) (ratR.mul (vF n) (vF N))) =
          ratR.add (qsumR (fun u => ratR.mul (vF u) (ratR.mul (LibCauchy.two ratR) (vF N))) n)
          (ratR.mul (vF n) (ratR.mul (LibCauchy.two ratR) (vF N)))
        rw [ih]; unfold LibCauchy.two; lib_ring
    exact g N
  rw [ew] at hc
  have hle : Le (ratR.mul (qsumR (fun u => vF u) N) (ratR.mul (LibCauchy.two ratR) (vF N)))
      (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF N)) := by
    have s3 : Le (qsumR (fun u => vF u) N) three := ifact_sum N
    show ratPos.nn (sub ratR (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF N))
      (ratR.mul (qsumR (fun u => vF u) N) (ratR.mul (LibCauchy.two ratR) (vF N))))
    rw [show sub ratR (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF N))
      (ratR.mul (qsumR (fun u => vF u) N) (ratR.mul (LibCauchy.two ratR) (vF N))) =
      ratR.mul (sub ratR three (qsumR (fun u => vF u) N)) (ratR.mul (LibCauchy.two ratR) (vF N)) by unfold sub; lib_ring]
    exact ratPos.nn_mul _ _ s3 (ratPos.nn_mul _ _ ⟨2, rfl⟩ (nn_ifact N))
  have h4 := close_add ratR ratPos (close_refl ratR ratPos nn_zero' ratR.one) (close_mono ratR ratPos hle hc)
  rw [show ratR.add ratR.zero (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF N)) =
    ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF N) by lib_ring,
    show ratR.add ratR.one ratR.zero = ratR.one by lib_ring] at h4
  exact h4

end Open.YangMillsC.Pyth

#print axioms Open.YangMillsC.Pyth.qpow_add
#print axioms Open.YangMillsC.Pyth.pair
#print axioms Open.YangMillsC.Pyth.row
#print axioms Open.YangMillsC.Pyth.box_gen
#print axioms Open.YangMillsC.Pyth.diag_form
#print axioms Open.YangMillsC.Pyth.diag_one
#print axioms Open.YangMillsC.Pyth.diag_trunc_one
#print axioms Open.YangMillsC.Pyth.sgn_abs
#print axioms Open.YangMillsC.Pyth.one_le_qN
#print axioms Open.YangMillsC.Pyth.inv_abs
#print axioms Open.YangMillsC.Pyth.m1
#print axioms Open.YangMillsC.Pyth.cv2_bnd
#print axioms Open.YangMillsC.Pyth.lt_ex
#print axioms Open.YangMillsC.Pyth.corner_bnd
#print axioms Open.YangMillsC.Pyth.sum_close_lt
#print axioms Open.YangMillsC.Pyth.pyth
