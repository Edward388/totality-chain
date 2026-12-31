/-
  ym/TwHerm — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 56): two coupled polarisations with complex links.
  The blocks of the elimination are hermitian, (A_n, B_n; conj B_n, D_n) with A_n, D_n real and Δ_n = A_n D_n − |B_n|²; the links are complex matrices with
  columns (v_n, y_n) and (z_n, w_n).
    schur    **|v|²/A ≤ (D |v|² − 2 Re(y conj(conj(B) v)) + A |y|²)/Δ**
    dia      A_n C_n ≤ C_{n+1}, C the determinant of ym/TwPiv with the diagonal P and any numbers b_n ≥ 0 with b_n/A_n ≤ s_n
    two      **Π_{i<n} Δ_i ≤ C_n(P, |v|²) C_n(Q, |w|²)**
  With ym/TwReal.ovl the squares |v|² and |w|² are those of the overlaps of the real polarisations, up to the cost of the phases (ym/TwReal.loss).
  HYPOTHESES as in ym/TwTwo.two.  That Π Δ_n is the determinant of the form of the slice, and the link which closes the chain in time, are not treated
  here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwReal

namespace TwHerm

open YMChain QBinom UVRec GaussLoss
open TwPiv (C C_s)
open TwGroup (mul2)
open TwTwo (Pi Pi_nn)
open TwMode (Cx cm ca cn cc cq re)
open TwDrift (cq_nn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the new diagonal entry, times the determinant of the block -/
def nd (A D : R) (B v y : Cx R) : R := K.add (K.add (K.mul D (cq K v)) (K.neg (K.mul (tw K) (re K y (cm K (cc K B) v))))) (K.mul A (cq K y))

/-- **the inequality of the blocks** -/
theorem schur (A D a i : R) (B v y : Cx R) (a0 : O.le K.zero a) (i0 : O.le K.zero i) (ha : K.mul a A = K.one) (hi : K.mul i (K.add (K.mul A D) (K.neg (cq K B))) = K.one) :
    O.le (K.mul a (cq K v)) (K.mul i (nd K A D B v y)) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ a0 i0) (cq_nn K O (ca K (cm K (cc K B) v) (cn K ⟨K.mul A y.a, K.mul A y.b⟩)))) ?_
  have e : K.mul (K.mul a i) (cq K (ca K (cm K (cc K B) v) (cn K ⟨K.mul A y.a, K.mul A y.b⟩))) =
      K.add (K.mul (K.mul a A) (K.mul i (nd K A D B v y))) (K.neg (K.mul (K.mul i (K.add (K.mul A D) (K.neg (cq K B)))) (K.mul a (cq K v)))) := by
    unfold nd
    cases B
    cases v
    cases y
    dsimp only [cq, ca, cn, cm, cc, re]
    unfold tw
    lib_ring
  rw [e, ha, hi]
  generalize nd K A D B v y = z
  generalize cq K v = x
  lib_ring

section
variable (P b : Nat → R) (b0 : ∀ n, O.le K.zero (b n)) (A a s : Nat → R) (a0 : ∀ n, O.le K.zero (a n)) (ha : ∀ n, K.mul (a n) (A n) = K.one) (A0 : A 0 = P 0)
  (As : ∀ n, A (n + 1) = K.add (P (n + 1)) (K.neg (s n))) (sc : ∀ n, O.le (K.mul (a n) (b n)) (s n)) (C0 : ∀ n, O.le K.zero (C K P b n))

include b0 a0 ha A0 As sc C0 in
/-- **the diagonal of the blocks** -/
theorem dia : ∀ n, O.le (K.mul (A n) (C K P b n)) (C K P b (n + 1))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (A 0) K.one = P 0
      rw [A0]
      lib_ring)
  | n + 1 => by
    have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (b0 n) (a0 n)) (to_sub K O _ _ (dia n))
    have r := O.mul_nonneg _ _ (C0 (n + 1)) (to_sub K O _ _ (sc n))
    refine of_cert K O _ _ _ (nn_add K O _ _ q r) ?_
    rw [C_s, As]
    have e := ha n
    revert e
    generalize C K P b (n + 1) = c'
    generalize C K P b n = c
    generalize A n = x
    generalize a n = y
    generalize b n = z
    generalize s n = t
    generalize P (n + 1) = p
    intro e
    have f : K.mul (K.mul z y) (K.add c' (K.neg (K.mul x c))) = K.add (K.mul (K.mul z y) c') (K.neg (K.mul (K.mul y x) (K.mul z c))) := by lib_ring
    rw [f, e]
    lib_ring

include b0 a0 ha A0 As sc C0 in
theorem prod (An : ∀ n, O.le K.zero (A n)) : ∀ n, O.le (Pi K A n) (C K P b n)
  | 0 => O.le_refl _
  | n + 1 => by
    refine O.le_trans _ _ _ ?_ (dia K O P b b0 A a s a0 ha A0 As sc C0 n)
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (An n) (to_sub K O _ _ (prod An n))) ?_
    show _ = K.mul (A n) _
    show K.add (K.mul (A n) (C K P b n)) (K.neg (K.mul (A n) (Pi K A n))) = _
    generalize C K P b n = c
    generalize Pi K A n = c'
    lib_ring
end

/-- **two polarisations with complex links** -/
theorem two (P Q A D a d i : Nat → R) (B v y z w : Nat → Cx R) (h1 : O.le K.zero K.one) (a0 : ∀ n, O.le K.zero (a n)) (d0 : ∀ n, O.le K.zero (d n)) (i0 : ∀ n, O.le K.zero (i n))
    (An : ∀ n, O.le K.zero (A n)) (Dn : ∀ n, O.le K.zero (D n)) (Δn : ∀ n, O.le K.zero (K.add (K.mul (A n) (D n)) (K.neg (cq K (B n)))))
    (ha : ∀ n, K.mul (a n) (A n) = K.one) (hd : ∀ n, K.mul (d n) (D n) = K.one) (hi : ∀ n, K.mul (i n) (K.add (K.mul (A n) (D n)) (K.neg (cq K (B n)))) = K.one)
    (A0 : A 0 = P 0) (D0 : D 0 = Q 0) (As : ∀ n, A (n + 1) = K.add (P (n + 1)) (K.neg (K.mul (i n) (nd K (A n) (D n) (B n) (v n) (y n)))))
    (Ds : ∀ n, D (n + 1) = K.add (Q (n + 1)) (K.neg (K.mul (i n) (nd K (D n) (A n) (cc K (B n)) (w n) (z n)))))
    (C1 : ∀ n, O.le K.zero (C K P (fun i => cq K (v i)) n)) (C2 : ∀ n, O.le K.zero (C K Q (fun i => cq K (w i)) n)) (n : Nat) :
    O.le (Pi K (fun n => K.add (K.mul (A n) (D n)) (K.neg (cq K (B n)))) n) (K.mul (C K P (fun i => cq K (v i)) n) (C K Q (fun i => cq K (w i)) n)) := by
  have p := prod K O P (fun i => cq K (v i)) (fun n => cq_nn K O (v n)) A a _ a0 ha A0 As (fun n => schur K O (A n) (D n) (a n) (i n) (B n) (v n) (y n) (a0 n) (i0 n) (ha n) (hi n)) C1 An n
  have q := prod K O Q (fun i => cq K (w i)) (fun n => cq_nn K O (w n)) D d _ d0 hd D0 Ds (fun n => schur K O (D n) (A n) (d n) (i n) (cc K (B n)) (w n) (z n) (d0 n) (i0 n) (hd n) (by
    rw [← hi n]
    dsimp only [cq, cc]
    lib_ring)) C2 Dn n
  have r : ∀ n, O.le (Pi K (fun n => K.add (K.mul (A n) (D n)) (K.neg (cq K (B n)))) n) (K.mul (Pi K A n) (Pi K D n)) := fun n => by
    induction n with
    | zero => exact R2aAbs.leq K O _ _ (by
        show K.one = K.mul K.one K.one
        lib_ring)
    | succ n ih =>
      have t : O.le (K.add (K.mul (A n) (D n)) (K.neg (cq K (B n)))) (K.mul (A n) (D n)) := of_cert K O _ _ _ (cq_nn K O (B n)) (by
        generalize cq K (B n) = x
        lib_ring)
      refine O.le_trans _ _ _ (mul2 K O _ _ _ _ (Δn n) (Pi_nn K O h1 _ Δn n) t ih) (R2aAbs.leq K O _ _ ?_)
      show _ = K.mul (K.mul (A n) (Pi K A n)) (K.mul (D n) (Pi K D n))
      generalize Pi K A n = u
      generalize Pi K D n = u'
      lib_ring
  exact O.le_trans _ _ _ (r n) (mul2 K O _ _ _ _ (Pi_nn K O h1 A An n) (Pi_nn K O h1 D Dn n) p q)

end TwHerm
#print axioms TwHerm.schur
#print axioms TwHerm.dia
#print axioms TwHerm.prod
#print axioms TwHerm.two
