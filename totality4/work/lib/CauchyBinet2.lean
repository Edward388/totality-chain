/-
  lib/CauchyBinet2.lean — T46 shared library (G974–G975): 2×2 Cauchy–Binet (any commutative ring), TP2 products.

    lt j j′              [j < j′] ∈ {0, 1}
    det2A, det2B         2×2 minors
    cauchy_binet2        (AB)_{ik}(AB)_{i′k′} − (AB)_{ik′}(AB)_{i′k} = Σ_{j,j′<n} [j<j′]·det₂A_{(i,i′),(j,j′)}·det₂B_{(j,j′),(k,k′)}
    tp2_mul              under a positivity predicate P: if the 2×2 minors (j < j′) of A and B satisfy P, so do those of AB (TP2 product)
  (Algebraic basis for agent3 G44 (A): the log-concavity target of a product decomposes into products D·D of monotonicity minors.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPPos

namespace LibCauchyBinet2
open DetChain LibRing LibSum LibSemi LibTPPos

variable {R : Type} (K : CRing R)

def lt (j j' : Nat) : R := cond (decide (j < j')) K.one K.zero

def mm (n : Nat) (A B : Nat → Nat → R) (i k : Nat) : R := sum (toSemi K) (fun j => K.mul (A i j) (B j k)) (rng n)

def det2A (A : Nat → Nat → R) (i i' j j' : Nat) : R := sub K (K.mul (A i j) (A i' j')) (K.mul (A i j') (A i' j))
def det2B (B : Nat → Nat → R) (j j' k k' : Nat) : R := sub K (K.mul (B j k) (B j' k')) (K.mul (B j k') (B j' k))

/-- Split the (j, j′) term into the parts j < j′ and j′ < j (zero when equal). -/
theorem split_pair (A B : Nat → Nat → R) (i i' k k' j j' : Nat) :
    K.mul (K.mul (A i j) (A i' j')) (det2B K B j j' k k')
      = K.add (K.mul (lt K j j') (K.mul (K.mul (A i j) (A i' j')) (det2B K B j j' k k')))
          (K.mul (lt K j' j) (K.mul (K.mul (A i j) (A i' j')) (det2B K B j j' k k'))) := by
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h, decide_eq_false (Nat.lt_asymm h)]
    show _ = K.add (K.mul K.one _) (K.mul K.zero _); lib_ring
  | inr h =>
    cases Nat.lt_or_ge j' j with
    | inl h' =>
      rw [decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h']
      show _ = K.add (K.mul K.zero _) (K.mul K.one _); lib_ring
    | inr h' =>
      have e : j = j' := Nat.le_antisymm h' h
      subst e
      rw [decide_eq_false (Nat.lt_irrefl j)]
      unfold det2B sub
      show _ = K.add (K.mul K.zero _) (K.mul K.zero _); lib_ring

/-- **2×2 Cauchy–Binet.** -/
theorem cauchy_binet2 (n : Nat) (A B : Nat → Nat → R) (i i' k k' : Nat) :
    sub K (K.mul (mm K n A B i k) (mm K n A B i' k')) (K.mul (mm K n A B i k') (mm K n A B i' k))
      = sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j') (K.mul (det2A K A i i' j j') (det2B K B j j' k k'))) (rng n)) (rng n) := by
  unfold mm
  let T := fun j j' => K.mul (K.mul (A i j) (A i' j')) (det2B K B j j' k k')
  have m1 : K.mul (sum (toSemi K) (fun j => K.mul (A i j) (B j k)) (rng n)) (sum (toSemi K) (fun j => K.mul (A i' j) (B j k')) (rng n))
      = sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (K.mul (A i j) (B j k)) (K.mul (A i' j') (B j' k'))) (rng n)) (rng n) :=
    sum_mul_sum (toSemi K) _ _ _ _
  have m2 : K.mul (sum (toSemi K) (fun j => K.mul (A i j) (B j k')) (rng n)) (sum (toSemi K) (fun j => K.mul (A i' j) (B j k)) (rng n))
      = sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (K.mul (A i j) (B j k')) (K.mul (A i' j') (B j' k))) (rng n)) (rng n) :=
    sum_mul_sum (toSemi K) _ _ _ _
  rw [m1, m2, ← LibSum.sum_sub K]
  have e1 : ∀ j, sub K (sum (toSemi K) (fun j' => K.mul (K.mul (A i j) (B j k)) (K.mul (A i' j') (B j' k'))) (rng n))
        (sum (toSemi K) (fun j' => K.mul (K.mul (A i j) (B j k')) (K.mul (A i' j') (B j' k))) (rng n))
      = sum (toSemi K) (fun j' => K.add (K.mul (lt K j j') (T j j')) (K.mul (lt K j' j) (T j j'))) (rng n) := by
    intro j
    rw [← LibSum.sum_sub K]
    refine sum_ext (toSemi K) _ _ (fun j' => ?_) _
    rw [← split_pair K A B i i' k k' j j']
    show sub K _ _ = K.mul (K.mul (A i j) (A i' j')) (det2B K B j j' k k')
    unfold det2B sub; lib_ring
  rw [sum_ext (toSemi K) _ _ e1]
  have e2 : ∀ j, sum (toSemi K) (fun j' => K.add (K.mul (lt K j j') (T j j')) (K.mul (lt K j' j) (T j j'))) (rng n)
      = K.add (sum (toSemi K) (fun j' => K.mul (lt K j j') (T j j')) (rng n)) (sum (toSemi K) (fun j' => K.mul (lt K j' j) (T j j')) (rng n)) :=
    fun j => sum_add (toSemi K) _ _ _
  rw [sum_ext (toSemi K) _ _ e2]
  have e3 : sum (toSemi K) (fun j => K.add (sum (toSemi K) (fun j' => K.mul (lt K j j') (T j j')) (rng n)) (sum (toSemi K) (fun j' => K.mul (lt K j' j) (T j j')) (rng n))) (rng n)
      = K.add (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j') (T j j')) (rng n)) (rng n))
          (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j' j) (T j j')) (rng n)) (rng n)) :=
    sum_add (toSemi K) _ _ _
  rw [e3]
  have e4 : sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j' j) (T j j')) (rng n)) (rng n)
      = sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j') (T j' j)) (rng n)) (rng n) :=
    sum_swap (toSemi K) (fun j j' => K.mul (lt K j' j) (T j j')) (rng n) (rng n)
  rw [e4]
  have e5 : K.add (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j') (T j j')) (rng n)) (rng n))
        (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j') (T j' j)) (rng n)) (rng n))
      = sum (toSemi K) (fun j => K.add (sum (toSemi K) (fun j' => K.mul (lt K j j') (T j j')) (rng n)) (sum (toSemi K) (fun j' => K.mul (lt K j j') (T j' j)) (rng n))) (rng n) :=
    (sum_add (toSemi K) _ _ _).symm
  rw [e5]
  refine sum_ext (toSemi K) _ _ (fun j => ?_) _
  have e6 : K.add (sum (toSemi K) (fun j' => K.mul (lt K j j') (T j j')) (rng n)) (sum (toSemi K) (fun j' => K.mul (lt K j j') (T j' j)) (rng n))
      = sum (toSemi K) (fun j' => K.add (K.mul (lt K j j') (T j j')) (K.mul (lt K j j') (T j' j))) (rng n) :=
    (sum_add (toSemi K) _ _ _).symm
  rw [e6]
  refine sum_ext (toSemi K) _ _ (fun j' => ?_) _
  show K.add (K.mul (lt K j j') (K.mul (K.mul (A i j) (A i' j')) (det2B K B j j' k k'))) (K.mul (lt K j j') (K.mul (K.mul (A i j') (A i' j)) (det2B K B j' j k k'))) = _
  unfold det2A det2B sub; lib_ring

/-- **TP2 product.** -/
theorem tp2_mul (Q : Pos K) (n : Nat) (A B : Nat → Nat → R) (i i' k k' : Nat)
    (hA : ∀ j j', j < j' → Q.P (det2A K A i i' j j')) (hB : ∀ j j', j < j' → Q.P (det2B K B j j' k k')) :
    Q.P (sub K (K.mul (mm K n A B i k) (mm K n A B i' k')) (K.mul (mm K n A B i k') (mm K n A B i' k))) := by
  rw [cauchy_binet2]
  apply sum_nn' Q
  intro j _
  apply sum_nn' Q
  intro j' _
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h => rw [decide_eq_true h]; exact Q.mul _ _ Q.one (Q.mul _ _ (hA j j' h) (hB j j' h))
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show Q.P (K.mul K.zero _)
    rw [show K.mul K.zero (K.mul (det2A K A i i' j j') (det2B K B j j' k k')) = K.zero by lib_ring]; exact Q.zero
where
  sum_nn' (Q : Pos K) {A : Type} {f : A → R} : ∀ {l : List A}, (∀ x, x ∈ l → Q.P (f x)) → Q.P (sum (toSemi K) f l)
    | [], _ => Q.zero
    | x :: l, h => Q.add _ _ (h x (List.Mem.head l)) (sum_nn' Q (fun y hy => h y (List.Mem.tail x hy)))

end LibCauchyBinet2

#print axioms LibCauchyBinet2.split_pair
#print axioms LibCauchyBinet2.cauchy_binet2
#print axioms LibCauchyBinet2.tp2_mul
