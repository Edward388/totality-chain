/-
  ym/TwTwo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 44): two polarisations which are coupled, against two
  chains which are not.
  The form of the two polarisations is a chain of blocks with two rows: the diagonal blocks have the diagonals P_n and Q_n and any entries off the
  diagonal, the links are matrices L_n with columns (v_n, y_n) and (z_n, w_n).  Elimination from the first site gives the blocks (A_n, B_n; B_n, D_n) with
  determinant Δ_n = A_n D_n − B_n², and the determinant of the whole form is Π Δ_n.
    schur    **v²/A ≤ (D v² − 2 B v y + A y²)/Δ**
    dia      A_n C_n ≤ C_{n+1}, C the determinant of ym/TwPiv with the diagonal P and the squares v² of the links
    prod     so Π_{i<n} A_i ≤ C_n
    two      **Π_{i<n} Δ_i ≤ C_n(P, v²) C_n(Q, w²)**
  So the bounds of ym/TwEnds for one chain apply to each polarisation of ym/TwFrame by itself, and the gains add up to the trace.
  HYPOTHESES: the inverses of A_n, D_n and Δ_n exist and are ≥ 0, which holds for a positive form.  That Π Δ_n is the determinant of the form of the
  slice is block elimination and is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwFrame

namespace TwTwo

open YMChain QBinom UVRec GaussLoss
open TwPiv (C C_s)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the inequality of the blocks** -/
theorem schur (A B D a i v y : R) (a0 : O.le K.zero a) (i0 : O.le K.zero i) (ha : K.mul a A = K.one) (hi : K.mul i (K.add (K.mul A D) (K.neg (K.mul B B))) = K.one) :
    O.le (K.mul a (K.mul v v)) (K.mul i (K.add (K.add (K.mul D (K.mul v v)) (K.neg (K.mul (tw K) (K.mul B (K.mul v y))))) (K.mul A (K.mul y y)))) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ a0 i0) (TwistGap.sq0 K O (K.add (K.mul B v) (K.neg (K.mul A y))))) ?_
  have e : K.mul (K.mul a i) (K.mul (K.add (K.mul B v) (K.neg (K.mul A y))) (K.add (K.mul B v) (K.neg (K.mul A y)))) =
      K.add (K.mul (K.mul a A) (K.mul i (K.add (K.add (K.mul D (K.mul v v)) (K.neg (K.mul (tw K) (K.mul B (K.mul v y))))) (K.mul A (K.mul y y)))))
        (K.neg (K.mul (K.mul i (K.add (K.mul A D) (K.neg (K.mul B B)))) (K.mul a (K.mul v v)))) := by
    unfold tw
    lib_ring
  rw [e, ha, hi]
  lib_ring

section
variable (P v : Nat → R) (A a s : Nat → R) (a0 : ∀ n, O.le K.zero (a n)) (ha : ∀ n, K.mul (a n) (A n) = K.one) (A0 : A 0 = P 0)
  (As : ∀ n, A (n + 1) = K.add (P (n + 1)) (K.neg (s n))) (sc : ∀ n, O.le (K.mul (a n) (K.mul (v n) (v n))) (s n)) (C0 : ∀ n, O.le K.zero (C K P (fun i => K.mul (v i) (v i)) n))

include a0 ha A0 As sc C0 in
/-- **the diagonal of the blocks** -/
theorem dia : ∀ n, O.le (K.mul (A n) (C K P (fun i => K.mul (v i) (v i)) n)) (C K P (fun i => K.mul (v i) (v i)) (n + 1))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (A 0) K.one = P 0
      rw [A0]
      lib_ring)
  | n + 1 => by
    have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (v n)) (a0 n)) (to_sub K O _ _ (dia n))
    have r := O.mul_nonneg _ _ (C0 (n + 1)) (to_sub K O _ _ (sc n))
    refine of_cert K O _ _ _ (nn_add K O _ _ q r) ?_
    rw [C_s, As]
    have e := ha n
    revert e
    generalize C K P (fun i => K.mul (v i) (v i)) (n + 1) = c'
    generalize C K P (fun i => K.mul (v i) (v i)) n = c
    generalize A n = x
    generalize a n = y
    generalize v n = z
    generalize s n = t
    generalize P (n + 1) = p
    intro e
    have f : K.mul (K.mul (K.mul z z) y) (K.add c' (K.neg (K.mul x c))) = K.add (K.mul (K.mul (K.mul z z) y) c') (K.neg (K.mul (K.mul y x) (K.mul (K.mul z z) c))) := by lib_ring
    rw [f, e]
    lib_ring

/-- a product along the chain -/
def Pi (f : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (f n) (Pi f n)

include a0 ha A0 As sc C0 in
theorem prod (An : ∀ n, O.le K.zero (A n)) : ∀ n, O.le (Pi K A n) (C K P (fun i => K.mul (v i) (v i)) n)
  | 0 => O.le_refl _
  | n + 1 => O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (An n) (to_sub K O _ _ (prod An n))) (by
      show _ = K.mul (A n) _
      lib_ring : K.add (K.mul (A n) (C K P (fun i => K.mul (v i) (v i)) n)) (K.neg (K.mul (A n) (Pi K A n))) = _)) (dia K O P v A a s a0 ha A0 As sc C0 n)
end

theorem Pi_nn (h1 : O.le K.zero K.one) (f : Nat → R) (h : ∀ n, O.le K.zero (f n)) : ∀ n, O.le K.zero (Pi K f n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ (h n) (Pi_nn h1 f h n)

variable (P Q v y z w A B D a d i : Nat → R)

/-- **two coupled polarisations** -/
theorem two (h1 : O.le K.zero K.one) (a0 : ∀ n, O.le K.zero (a n)) (d0 : ∀ n, O.le K.zero (d n)) (i0 : ∀ n, O.le K.zero (i n)) (An : ∀ n, O.le K.zero (A n)) (Dn : ∀ n, O.le K.zero (D n))
    (Δn : ∀ n, O.le K.zero (K.add (K.mul (A n) (D n)) (K.neg (K.mul (B n) (B n)))))
    (ha : ∀ n, K.mul (a n) (A n) = K.one) (hd : ∀ n, K.mul (d n) (D n) = K.one) (hi : ∀ n, K.mul (i n) (K.add (K.mul (A n) (D n)) (K.neg (K.mul (B n) (B n)))) = K.one)
    (A0 : A 0 = P 0) (D0 : D 0 = Q 0)
    (As : ∀ n, A (n + 1) = K.add (P (n + 1)) (K.neg (K.mul (i n) (K.add (K.add (K.mul (D n) (K.mul (v n) (v n))) (K.neg (K.mul (tw K) (K.mul (B n) (K.mul (v n) (y n)))))) (K.mul (A n) (K.mul (y n) (y n)))))))
    (Ds : ∀ n, D (n + 1) = K.add (Q (n + 1)) (K.neg (K.mul (i n) (K.add (K.add (K.mul (A n) (K.mul (w n) (w n))) (K.neg (K.mul (tw K) (K.mul (B n) (K.mul (w n) (z n)))))) (K.mul (D n) (K.mul (z n) (z n)))))))
    (C1 : ∀ n, O.le K.zero (C K P (fun i => K.mul (v i) (v i)) n)) (C2 : ∀ n, O.le K.zero (C K Q (fun i => K.mul (w i) (w i)) n)) (n : Nat) :
    O.le (Pi K (fun n => K.add (K.mul (A n) (D n)) (K.neg (K.mul (B n) (B n)))) n) (K.mul (C K P (fun i => K.mul (v i) (v i)) n) (C K Q (fun i => K.mul (w i) (w i)) n)) := by
  have p := prod K O P v A a _ a0 ha A0 As (fun n => schur K O (A n) (B n) (D n) (a n) (i n) (v n) (y n) (a0 n) (i0 n) (ha n) (hi n)) C1 An n
  have q := prod K O Q w D d _ d0 hd D0 Ds (fun n => schur K O (D n) (B n) (A n) (d n) (i n) (w n) (z n) (d0 n) (i0 n) (hd n) (by
    rw [← hi n]
    lib_ring)) C2 Dn n
  have r : ∀ n, O.le (Pi K (fun n => K.add (K.mul (A n) (D n)) (K.neg (K.mul (B n) (B n)))) n) (K.mul (Pi K A n) (Pi K D n)) := fun n => by
    induction n with
    | zero => exact R2aAbs.leq K O _ _ (by
        show K.one = K.mul K.one K.one
        lib_ring)
    | succ n ih =>
      have t : O.le (K.add (K.mul (A n) (D n)) (K.neg (K.mul (B n) (B n)))) (K.mul (A n) (D n)) := of_cert K O _ _ _ (TwistGap.sq0 K O (B n)) (by lib_ring)
      refine O.le_trans _ _ _ (mul2 K O _ _ _ _ (Δn n) (Pi_nn K O h1 _ Δn n) t ih) (R2aAbs.leq K O _ _ ?_)
      show _ = K.mul (K.mul (A n) (Pi K A n)) (K.mul (D n) (Pi K D n))
      generalize Pi K A n = u
      generalize Pi K D n = u'
      lib_ring
  exact O.le_trans _ _ _ (r n) (mul2 K O _ _ _ _ (Pi_nn K O h1 A An n) (Pi_nn K O h1 D Dn n) p q)

end TwTwo
#print axioms TwTwo.schur
#print axioms TwTwo.dia
#print axioms TwTwo.prod
#print axioms TwTwo.Pi_nn
#print axioms TwTwo.two
