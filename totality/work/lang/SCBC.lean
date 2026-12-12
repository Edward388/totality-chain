/-
  lang/SCBC — SC_MAP step S5 on the linear-algebra level (Kleiman: the standard conjecture B implies C). In a ring S
  of operators that need not commute, let A be a set of operators closed under sums, products and negatives,
  containing 1 (think: the algebraic correspondences acting on cohomology). Let e_0, …, e_(n−1) be orthogonal
  idempotents with Σ e_j = 1 (the Künneth projectors) and c_i central weights in A with
      L Λ − Λ L = h = Σ c_i e_i                                     ([L, Λ] = h, the weight operator)
  If L ∈ A and Λ ∈ A (hypothesis B), then every projector e_k is in A (conclusion C), as soon as
  Π_(i ≠ k) (c_k − c_i) has an inverse d in A:
      Π_(i ∈ l) (h − c_i) = Π_(i ∈ l) (c_k − c_i) · e_k             (lagrange, l = the other indices)
      e_k = d · Π_(i ∈ l) (h − c_i)  ∈ A.
    NRing, add_zero, idem_zero, zero_mul, mul_zero, neg_unique, neg_mul, mul_neg, sb, sub_mul
                       rings without commutativity and their first identities
    Cen, cen_one, cen_mul, cen_sub    central elements
    sumN, sum_mul_r, mul_sum_l, sum_zero, sum_delta, hOp, Orth, h_e, sub_e
    prodR, prod_e, prod_zero, lagrange
    b_imp_c            L, Λ ∈ A ⇒ e_k ∈ A
  Lean 4 core only; proofs by hand, no axioms.
-/

namespace SCBC

/-- a ring whose multiplication need not commute. -/
structure NRing (R : Type) where
  add : R → R → R
  mul : R → R → R
  neg : R → R
  zero : R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  ldistrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  rdistrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

section
variable {R : Type} (S : NRing R)

theorem add_zero (a : R) : S.add a S.zero = a := (S.add_comm a S.zero).trans (S.zero_add a)

/-- x + x = x ⇒ x = 0. -/
theorem idem_zero (x : R) (h : S.add x x = x) : x = S.zero :=
  calc x = S.add x S.zero := (add_zero S x).symm
    _ = S.add x (S.add x (S.neg x)) := by rw [S.add_neg]
    _ = S.add (S.add x x) (S.neg x) := (S.add_assoc x x (S.neg x)).symm
    _ = S.add x (S.neg x) := by rw [h]
    _ = S.zero := S.add_neg x

theorem zero_mul (a : R) : S.mul S.zero a = S.zero :=
  idem_zero S _ (by rw [← S.rdistrib, S.zero_add])

theorem mul_zero (a : R) : S.mul a S.zero = S.zero :=
  idem_zero S _ (by rw [← S.ldistrib, S.zero_add])

theorem neg_unique (x y : R) (h : S.add x y = S.zero) : y = S.neg x :=
  calc y = S.add S.zero y := (S.zero_add y).symm
    _ = S.add (S.add x (S.neg x)) y := by rw [S.add_neg]
    _ = S.add (S.add (S.neg x) x) y := by rw [S.add_comm x (S.neg x)]
    _ = S.add (S.neg x) (S.add x y) := S.add_assoc _ _ _
    _ = S.add (S.neg x) S.zero := by rw [h]
    _ = S.neg x := add_zero S _

theorem neg_mul (a b : R) : S.mul (S.neg a) b = S.neg (S.mul a b) :=
  neg_unique S (S.mul a b) (S.mul (S.neg a) b) (by rw [← S.rdistrib, S.add_neg, zero_mul])

theorem mul_neg (a b : R) : S.mul a (S.neg b) = S.neg (S.mul a b) :=
  neg_unique S (S.mul a b) (S.mul a (S.neg b)) (by rw [← S.ldistrib, S.add_neg, mul_zero])

/-- a − b. -/
def sb (a b : R) : R := S.add a (S.neg b)

theorem sub_mul (a b c : R) : S.mul (sb S a b) c = sb S (S.mul a c) (S.mul b c) := by
  show S.mul (S.add a (S.neg b)) c = S.add (S.mul a c) (S.neg (S.mul b c))
  rw [S.rdistrib, neg_mul]

theorem mul_sub (a b c : R) : S.mul c (sb S a b) = sb S (S.mul c a) (S.mul c b) := by
  show S.mul c (S.add a (S.neg b)) = S.add (S.mul c a) (S.neg (S.mul c b))
  rw [S.ldistrib, mul_neg]

theorem sub_self (a : R) : sb S a a = S.zero := S.add_neg a

/-- z commutes with everything. -/
def Cen (z : R) : Prop := ∀ x, S.mul z x = S.mul x z

theorem cen_one : Cen S S.one := fun x => (S.one_mul x).trans (S.mul_one x).symm

theorem cen_mul (a b : R) (ha : Cen S a) (hb : Cen S b) : Cen S (S.mul a b) := fun x =>
  calc S.mul (S.mul a b) x = S.mul a (S.mul b x) := S.mul_assoc a b x
    _ = S.mul a (S.mul x b) := by rw [hb x]
    _ = S.mul (S.mul a x) b := (S.mul_assoc a x b).symm
    _ = S.mul (S.mul x a) b := by rw [ha x]
    _ = S.mul x (S.mul a b) := S.mul_assoc x a b

theorem cen_sub (a b : R) (ha : Cen S a) (hb : Cen S b) : Cen S (sb S a b) := fun x => by
  rw [sub_mul, mul_sub, ha x, hb x]

/-- Σ_(i<n) f i. -/
def sumN (f : Nat → R) : Nat → R
  | 0 => S.zero
  | n + 1 => S.add (sumN f n) (f n)

theorem sum_mul_r (f : Nat → R) (x : R) : ∀ m, S.mul (sumN S f m) x = sumN S (fun i => S.mul (f i) x) m
  | 0 => zero_mul S x
  | m + 1 => by
    show S.mul (S.add (sumN S f m) (f m)) x = S.add (sumN S (fun i => S.mul (f i) x) m) (S.mul (f m) x)
    rw [S.rdistrib, sum_mul_r f x m]

theorem mul_sum_l (x : R) (f : Nat → R) : ∀ m, S.mul x (sumN S f m) = sumN S (fun i => S.mul x (f i)) m
  | 0 => mul_zero S x
  | m + 1 => by
    show S.mul x (S.add (sumN S f m) (f m)) = S.add (sumN S (fun i => S.mul x (f i)) m) (S.mul x (f m))
    rw [S.ldistrib, mul_sum_l x f m]

theorem sum_zero (f : Nat → R) : ∀ m, (∀ i, i < m → f i = S.zero) → sumN S f m = S.zero
  | 0, _ => rfl
  | m + 1, h => by
    show S.add (sumN S f m) (f m) = S.zero
    rw [sum_zero f m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), S.zero_add]

theorem sum_delta (f : Nat → R) (k : Nat) : ∀ m, k < m → (∀ i, i < m → (i = k → False) → f i = S.zero) →
    sumN S f m = f k
  | 0, hk, _ => absurd hk (Nat.not_lt_zero k)
  | m + 1, hk, h => by
    show S.add (sumN S f m) (f m) = f k
    cases Nat.lt_or_ge k m with
    | inl hkm =>
      rw [sum_delta f k m hkm (fun i hi hik => h i (Nat.lt_succ_of_lt hi) hik),
        h m (Nat.lt_succ_self m) (fun e => Nat.lt_irrefl k (by rw [e] at hkm; exact hkm)), add_zero]
    | inr hge =>
      have e : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      rw [sum_zero S f m (fun i hi => h i (Nat.lt_succ_of_lt hi)
        (fun eik => Nat.lt_irrefl k (Nat.lt_of_lt_of_le (by rw [eik] at hi; exact hi) hge))), S.zero_add, e]

/-- the weight operator h = Σ c_i e_i. -/
def hOp (c e : Nat → R) (n : Nat) : R := sumN S (fun i => S.mul (c i) (e i)) n

/-- orthogonal idempotents e_0, …, e_(n−1). -/
def Orth (n : Nat) (e : Nat → R) : Prop :=
  (∀ i, i < n → S.mul (e i) (e i) = e i) ∧
  (∀ i j, i < n → j < n → (i = j → False) → S.mul (e i) (e j) = S.zero)

/-- h e_j = c_j e_j. -/
theorem h_e (n : Nat) (c e : Nat → R) (ho : Orth S n e) (j : Nat) (hj : j < n) :
    S.mul (hOp S c e n) (e j) = S.mul (c j) (e j) := by
  show S.mul (sumN S (fun i => S.mul (c i) (e i)) n) (e j) = S.mul (c j) (e j)
  rw [sum_mul_r]
  rw [sum_delta S (fun i => S.mul (S.mul (c i) (e i)) (e j)) j n hj (fun i hi hij => by
    show S.mul (S.mul (c i) (e i)) (e j) = S.zero
    rw [S.mul_assoc, ho.2 i j hi hj hij, mul_zero])]
  show S.mul (S.mul (c j) (e j)) (e j) = S.mul (c j) (e j)
  rw [S.mul_assoc, ho.1 j hj]

/-- (h − c_i) e_j = (c_j − c_i) e_j. -/
theorem sub_e (n : Nat) (c e : Nat → R) (ho : Orth S n e) (i j : Nat) (hj : j < n) :
    S.mul (sb S (hOp S c e n) (c i)) (e j) = S.mul (sb S (c j) (c i)) (e j) := by
  rw [sub_mul, sub_mul, h_e S n c e ho j hj]

/-- the product f(i_1) · f(i_2) ⋯ over a list. -/
def prodR (f : Nat → R) : List Nat → R
  | [] => S.one
  | i :: l => S.mul (f i) (prodR f l)

theorem cen_prod (f : Nat → R) (hf : ∀ i, Cen S (f i)) : ∀ l, Cen S (prodR S f l)
  | [] => cen_one S
  | i :: l => cen_mul S _ _ (hf i) (cen_prod f hf l)

/-- Π (h − c_i) · e_j = Π (c_j − c_i) · e_j. -/
theorem prod_e (n : Nat) (c e : Nat → R) (hc : ∀ i, Cen S (c i)) (ho : Orth S n e) (j : Nat) (hj : j < n) :
    ∀ l, S.mul (prodR S (fun i => sb S (hOp S c e n) (c i)) l) (e j)
      = S.mul (prodR S (fun i => sb S (c j) (c i)) l) (e j)
  | [] => rfl
  | i :: l =>
    have cq := cen_prod S (fun i => sb S (c j) (c i)) (fun i => cen_sub S _ _ (hc j) (hc i)) l
    calc S.mul (S.mul (sb S (hOp S c e n) (c i)) (prodR S (fun i => sb S (hOp S c e n) (c i)) l)) (e j)
        = S.mul (sb S (hOp S c e n) (c i)) (S.mul (prodR S (fun i => sb S (hOp S c e n) (c i)) l) (e j)) :=
          S.mul_assoc _ _ _
      _ = S.mul (sb S (hOp S c e n) (c i)) (S.mul (prodR S (fun i => sb S (c j) (c i)) l) (e j)) := by
          rw [prod_e n c e hc ho j hj l]
      _ = S.mul (S.mul (sb S (hOp S c e n) (c i)) (prodR S (fun i => sb S (c j) (c i)) l)) (e j) :=
          (S.mul_assoc _ _ _).symm
      _ = S.mul (S.mul (prodR S (fun i => sb S (c j) (c i)) l) (sb S (hOp S c e n) (c i))) (e j) := by
          rw [cq (sb S (hOp S c e n) (c i))]
      _ = S.mul (prodR S (fun i => sb S (c j) (c i)) l) (S.mul (sb S (hOp S c e n) (c i)) (e j)) :=
          S.mul_assoc _ _ _
      _ = S.mul (prodR S (fun i => sb S (c j) (c i)) l) (S.mul (sb S (c j) (c i)) (e j)) := by
          rw [sub_e S n c e ho i j hj]
      _ = S.mul (S.mul (prodR S (fun i => sb S (c j) (c i)) l) (sb S (c j) (c i))) (e j) :=
          (S.mul_assoc _ _ _).symm
      _ = S.mul (S.mul (sb S (c j) (c i)) (prodR S (fun i => sb S (c j) (c i)) l)) (e j) := by
          rw [cq (sb S (c j) (c i))]

/-- a product with the factor c_j − c_j is 0. -/
theorem prod_zero (c : Nat → R) (j : Nat) : ∀ l, List.Mem j l → prodR S (fun i => sb S (c j) (c i)) l = S.zero
  | [], h => nomatch h
  | _ :: l, List.Mem.head _ => by
    show S.mul (sb S (c j) (c j)) (prodR S (fun i => sb S (c j) (c i)) l) = S.zero
    rw [sub_self, zero_mul]
  | i :: l, List.Mem.tail _ ht => by
    show S.mul (sb S (c j) (c i)) (prodR S (fun i => sb S (c j) (c i)) l) = S.zero
    rw [prod_zero c j l ht, mul_zero]

/-- **Lagrange in a noncommutative ring**: Π_(i ∈ l) (h − c_i) = Π_(i ∈ l) (c_k − c_i) · e_k for l ⊇ the other
  indices. -/
theorem lagrange (n : Nat) (c e : Nat → R) (hc : ∀ i, Cen S (c i)) (ho : Orth S n e) (hsum : sumN S e n = S.one)
    (k : Nat) (hk : k < n) (l : List Nat) (hl : ∀ j, j < n → (j = k → False) → List.Mem j l) :
    prodR S (fun i => sb S (hOp S c e n) (c i)) l = S.mul (prodR S (fun i => sb S (c k) (c i)) l) (e k) := by
  have e1 : prodR S (fun i => sb S (hOp S c e n) (c i)) l
      = sumN S (fun j => S.mul (prodR S (fun i => sb S (hOp S c e n) (c i)) l) (e j)) n := by
    rw [← mul_sum_l, hsum, S.mul_one]
  rw [e1, sum_delta S (fun j => S.mul (prodR S (fun i => sb S (hOp S c e n) (c i)) l) (e j)) k n hk (fun j hj hjk => by
    show S.mul (prodR S (fun i => sb S (hOp S c e n) (c i)) l) (e j) = S.zero
    rw [prod_e S n c e hc ho j hj l, prod_zero S c j l (hl j hj hjk), zero_mul])]
  exact prod_e S n c e hc ho k hk l

/-- a set closed under the ring operations and containing every factor contains the product. -/
theorem closed_prod (A : R → Prop) (hmul : ∀ x y, A x → A y → A (S.mul x y)) (hone : A S.one) (f : Nat → R)
    (hf : ∀ i, A (f i)) : ∀ l, A (prodR S f l)
  | [] => hone
  | i :: l => hmul _ _ (hf i) (closed_prod A hmul hone f hf l)

/-- **S5 core (B ⇒ C)**: if L and Λ lie in a set A of operators closed under +, ·, −, containing 1, the weights
  c_i and an inverse d of Π_(i ≠ k) (c_k − c_i), and [L, Λ] = Σ c_i e_i, then the projector e_k lies in A. -/
theorem b_imp_c (A : R → Prop) (hadd : ∀ x y, A x → A y → A (S.add x y))
    (hmul : ∀ x y, A x → A y → A (S.mul x y)) (hneg : ∀ x, A x → A (S.neg x)) (hone : A S.one)
    (L Λ : R) (hL : A L) (hΛ : A Λ) (n : Nat) (c e : Nat → R) (hcA : ∀ i, A (c i)) (hc : ∀ i, Cen S (c i))
    (ho : Orth S n e) (hsum : sumN S e n = S.one) (hh : sb S (S.mul L Λ) (S.mul Λ L) = hOp S c e n)
    (k : Nat) (hk : k < n) (l : List Nat) (hl : ∀ j, j < n → (j = k → False) → List.Mem j l)
    (d : R) (hdA : A d) (hd : S.mul d (prodR S (fun i => sb S (c k) (c i)) l) = S.one) : A (e k) := by
  have hA : A (hOp S c e n) := by
    rw [← hh]
    exact hadd _ _ (hmul _ _ hL hΛ) (hneg _ (hmul _ _ hΛ hL))
  have hP : A (prodR S (fun i => sb S (hOp S c e n) (c i)) l) :=
    closed_prod S A hmul hone _ (fun i => hadd _ _ hA (hneg _ (hcA i))) l
  have eq : e k = S.mul d (prodR S (fun i => sb S (hOp S c e n) (c i)) l) := by
    rw [lagrange S n c e hc ho hsum k hk l hl, ← S.mul_assoc, hd, S.one_mul]
  rw [eq]
  exact hmul _ _ hdA hP

end

end SCBC

#print axioms SCBC.add_zero
#print axioms SCBC.idem_zero
#print axioms SCBC.zero_mul
#print axioms SCBC.mul_zero
#print axioms SCBC.neg_unique
#print axioms SCBC.neg_mul
#print axioms SCBC.mul_neg
#print axioms SCBC.sub_mul
#print axioms SCBC.mul_sub
#print axioms SCBC.sub_self
#print axioms SCBC.cen_one
#print axioms SCBC.cen_mul
#print axioms SCBC.cen_sub
#print axioms SCBC.sum_mul_r
#print axioms SCBC.mul_sum_l
#print axioms SCBC.sum_zero
#print axioms SCBC.sum_delta
#print axioms SCBC.h_e
#print axioms SCBC.sub_e
#print axioms SCBC.cen_prod
#print axioms SCBC.prod_e
#print axioms SCBC.prod_zero
#print axioms SCBC.lagrange
#print axioms SCBC.closed_prod
#print axioms SCBC.b_imp_c
