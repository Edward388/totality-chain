/-
  ym/GKS — T45, cycle 14: the first Griffiths inequality for ℤ₂ lattice gauge theory, any dimension.

  Link fields are Bool lists c of length L (u_l = ±1). A monomial is given by an exponent list n (one
  exponent per link): mono c n = Π_l u_l^(n_l). A plaquette p is the monomial with exponent 1 on its four
  links (or any 0/1 list); the plaquette weight is a + b U_p (e^{βU} = cosh β + sinh β U, a, b ≥ 0).
    mono_mul       mono c n · mono c m = mono c (n + m)
    link_int_nn    Σ_c mono c n = Π_l (1 + (−1)^(n_l)) ≥ 0
    gks1           Σ_c mono c n · Π_{q ∈ P} (a + b · mono c q) ≥ 0  for a, b ≥ 0
  With n the loop's link set: ⟨W(C)⟩ ≥ 0 for every loop, every lattice, every β ≥ 0 (GKS I).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LinkIntegral

namespace GKS

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R)

def fsOf (n : List Nat) : List (Bool → R) := n.map (fun k b => pwR K (sgn K b) k)

def mono (n : List Nat) (c : List Bool) : R := prodF K (fsOf K n) c

def zadd : List Nat → List Nat → List Nat
  | [], m => m
  | n, [] => n
  | a :: n, b :: m => (a + b) :: zadd n m

theorem pwR_add (x : R) (a : Nat) : ∀ b, pwR K x (a + b) = K.mul (pwR K x a) (pwR K x b)
  | 0 => by show pwR K x a = K.mul (pwR K x a) K.one; rw [K.mul_comm, K.one_mul]
  | b + 1 => by
    show K.mul (pwR K x (a + b)) x = K.mul (pwR K x a) (K.mul (pwR K x b) x)
    rw [pwR_add x a b, K.mul_assoc]

theorem mono_mul : ∀ (n m : List Nat) (c : List Bool), n.length = m.length →
    K.mul (mono K n c) (mono K m c) = mono K (zadd n m) c
  | [], [], _, _ => K.one_mul K.one
  | a :: n, b :: m, [], _ => K.one_mul K.one
  | a :: n, b :: m, x :: c, h => by
    show K.mul (K.mul (pwR K (sgn K x) a) (mono K n c)) (K.mul (pwR K (sgn K x) b) (mono K m c))
      = K.mul (pwR K (sgn K x) (a + b)) (mono K (zadd n m) c)
    rw [← mono_mul n m c (Nat.succ.inj h), pwR_add, K.mul_assoc, ← K.mul_assoc (mono K n c),
      K.mul_comm (mono K n c) (pwR K (sgn K x) b), K.mul_assoc, ← K.mul_assoc]
  | [], _ :: _, _, h => absurd h (Nat.noConfusion)
  | _ :: _, [], _, h => absurd h (Nat.noConfusion)

variable (O : ORing K)

theorem sgn_pow_nn (h1 : O.le K.zero K.one) : ∀ k, O.le K.zero (K.add (pwR K (sgn K true) k) (pwR K (sgn K false) k))
  | k => by
    -- (−1)^k is 1 or −1; the sum is 2 or 0
    have par : ∀ k, pwR K (K.neg K.one) k = K.one ∨ pwR K (K.neg K.one) k = K.neg K.one := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        cases ih with
        | inl h => exact Or.inr (by show K.mul _ _ = _; rw [h, K.one_mul])
        | inr h => exact Or.inl (by show K.mul _ _ = _; rw [h, negone_sq])
    show O.le K.zero (K.add (pwR K K.one k) (pwR K (K.neg K.one) k))
    rw [pw_one']
    cases par k with
    | inl h => rw [h]; have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
    | inr h => rw [h, K.add_neg]; exact O.le_refl _

theorem prodSum_nn (h1 : O.le K.zero K.one) : ∀ n : List Nat, O.le K.zero (prodSum K (fsOf K n))
  | [] => h1
  | k :: n => O.mul_nonneg _ _ (sgn_pow_nn K O h1 k) (prodSum_nn h1 n)

theorem len_fsOf (n : List Nat) : (fsOf K n).length = n.length := by
  induction n with
  | nil => rfl
  | cons _ n ih => exact congrArg Nat.succ ih

/-- **Link integrals of monomials are nonnegative.** -/
theorem link_int_nn (h1 : O.le K.zero K.one) (n : List Nat) :
    O.le K.zero (sumK K (mono K n) (bools n.length)) := by
  have e : sumK K (mono K n) (bools n.length) = prodSum K (fsOf K n) := by
    rw [← sum_prod_factor K (fsOf K n), len_fsOf]; rfl
  rw [e]; exact prodSum_nn K O h1 n

/-- `Π_{q ∈ P} (a + b · U_q)`. -/
def prodQ (a b : R) : List (List Nat) → List Bool → R
  | [], _ => K.one
  | q :: P, c => K.mul (K.add a (K.mul b (mono K q c))) (prodQ a b P c)

theorem len_zadd (L : Nat) : ∀ (n q : List Nat), n.length = L → q.length = L → (zadd n q).length = L
  | [], _, h1, h2 => h2
  | _ :: _, [], h1, _ => h1
  | _ :: n, _ :: q, h1, h2 => by
    cases L with
    | zero => exact absurd h1 Nat.noConfusion
    | succ L => exact congrArg Nat.succ (len_zadd L n q (Nat.succ.inj h1) (Nat.succ.inj h2))

omit O in
theorem zero_add_le' (O : ORing K) {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) := by
  have := O.add_le_add _ _ _ _ hx hy; rw [K.zero_add] at this; exact this

/-- **GKS I.** -/
theorem gks1 (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (L : Nat) :
    ∀ (P : List (List Nat)) (n : List Nat), n.length = L → (∀ q, memL q P → q.length = L) →
    O.le K.zero (sumK K (fun c => K.mul (mono K n c) (prodQ K a b P c)) (bools L))
  | [], n, hn, _ => by
    have := link_int_nn K O h1 n
    rw [hn] at this
    exact (sumK_ext K _ _ (fun c => (by show mono K n c = K.mul (mono K n c) K.one; rw [K.mul_comm, K.one_mul])) _) ▸ this
  | q :: P, n, hn, hP => by
    have hq : q.length = L := hP q (Or.inl rfl)
    have split : ∀ c, K.mul (mono K n c) (prodQ K a b (q :: P) c)
        = K.add (K.mul a (K.mul (mono K n c) (prodQ K a b P c))) (K.mul b (K.mul (mono K (zadd n q) c) (prodQ K a b P c))) := fun c => by
      show K.mul (mono K n c) (K.mul (K.add a (K.mul b (mono K q c))) (prodQ K a b P c)) = _
      rw [← mono_mul K n q c (hn.trans hq.symm), DetChain.right_distrib, K.distrib]
      rw [← K.mul_assoc (mono K n c) a, K.mul_comm (mono K n c) a, K.mul_assoc a]
      rw [← K.mul_assoc (mono K n c) (K.mul b (mono K q c)), ← K.mul_assoc (mono K n c) b (mono K q c),
        K.mul_comm (mono K n c) b, K.mul_assoc b (mono K n c) (mono K q c), K.mul_assoc b]
    rw [sumK_ext K _ _ split, sumK_add, ← mul_sumK, ← mul_sumK]
    have hz : (zadd n q).length = L := len_zadd L n q hn hq
    exact zero_add_le' K O (O.mul_nonneg _ _ ha (gks1 h1 a b ha hb L P n hn (fun r hr => hP r (Or.inr hr))))
      (O.mul_nonneg _ _ hb (gks1 h1 a b ha hb L P (zadd n q) hz (fun r hr => hP r (Or.inr hr))))

/-- Per-plaquette coefficients: `Π_{(q, a, b) ∈ P} (a + b · U_q)`. -/
def prodQ' : List (List Nat × R × R) → List Bool → R
  | [], _ => K.one
  | (q, a, b) :: P, c => K.mul (K.add a (K.mul b (mono K q c))) (prodQ' P c)

/-- **GKS I with plaquette-dependent nonnegative coefficients.** -/
theorem gks1' (h1 : O.le K.zero K.one) (L : Nat) :
    ∀ (P : List (List Nat × R × R)) (n : List Nat), n.length = L →
    (∀ t, memL t P → t.1.length = L ∧ O.le K.zero t.2.1 ∧ O.le K.zero t.2.2) →
    O.le K.zero (sumK K (fun c => K.mul (mono K n c) (prodQ' K P c)) (bools L))
  | [], n, hn, _ => by
    have := link_int_nn K O h1 n
    rw [hn] at this
    exact (sumK_ext K _ _ (fun c => (by show mono K n c = K.mul (mono K n c) K.one; rw [K.mul_comm, K.one_mul])) _) ▸ this
  | (q, a, b) :: P, n, hn, hP => by
    obtain ⟨hq, ha, hb⟩ := hP (q, a, b) (Or.inl rfl)
    have split : ∀ c, K.mul (mono K n c) (prodQ' K ((q, a, b) :: P) c)
        = K.add (K.mul a (K.mul (mono K n c) (prodQ' K P c))) (K.mul b (K.mul (mono K (zadd n q) c) (prodQ' K P c))) := fun c => by
      show K.mul (mono K n c) (K.mul (K.add a (K.mul b (mono K q c))) (prodQ' K P c)) = _
      rw [← mono_mul K n q c (hn.trans hq.symm), DetChain.right_distrib, K.distrib]
      rw [← K.mul_assoc (mono K n c) a, K.mul_comm (mono K n c) a, K.mul_assoc a]
      rw [← K.mul_assoc (mono K n c) (K.mul b (mono K q c)), ← K.mul_assoc (mono K n c) b (mono K q c),
        K.mul_comm (mono K n c) b, K.mul_assoc b (mono K n c) (mono K q c), K.mul_assoc b]
    rw [sumK_ext K _ _ split, sumK_add, ← mul_sumK, ← mul_sumK]
    exact zero_add_le' K O (O.mul_nonneg _ _ ha (gks1' h1 L P n hn (fun t ht => hP t (Or.inr ht))))
      (O.mul_nonneg _ _ hb (gks1' h1 L P (zadd n q) (len_zadd L n q hn hq) (fun t ht => hP t (Or.inr ht))))

omit O in
theorem perm4' (A X Y Z : R) : K.add (K.add A X) (K.add Y Z) = K.add (K.add A Z) (K.add Y X) := by
  rw [K.add_assoc A X, K.add_assoc A Z, K.add_comm Y Z, ← K.add_assoc X Z Y, K.add_comm X Z,
    K.add_assoc Z X Y, K.add_comm X Y]

/-- The doubled plaquette factor: `(a + b U)(a + b U S) = (a² + b² S) + ab (1 + S) U` for `U, S = ±1`,
    and both coefficients are `≥ 0` when `a ≥ b ≥ 0` and `S = ±1`. -/
theorem doubled_factor (a b U S : R) (hU : K.mul U U = K.one) :
    K.mul (K.add a (K.mul b U)) (K.add a (K.mul b (K.mul U S)))
      = K.add (K.add (K.mul a a) (K.mul (K.mul b b) S)) (K.mul (K.mul (K.mul a b) (K.add K.one S)) U) := by
  rw [K.distrib, DetChain.right_distrib, DetChain.right_distrib]
  -- (bU)(b U S) = b² S
  have e1 : K.mul (K.mul b U) (K.mul b (K.mul U S)) = K.mul (K.mul b b) S := by
    rw [K.mul_assoc b U, ← K.mul_assoc U b, K.mul_comm U b, K.mul_assoc b U, ← K.mul_assoc U U S, hU, K.one_mul,
      ← K.mul_assoc]
  rw [e1]
  -- a(b U S) + (bU) a = ab(1 + S) U   (after reordering)
  have e2 : K.add (K.mul a (K.mul b (K.mul U S))) (K.mul (K.mul b U) a) = K.mul (K.mul (K.mul a b) (K.add K.one S)) U := by
    rw [K.distrib (K.mul a b), K.mul_comm (K.mul a b) K.one, K.one_mul, DetChain.right_distrib, K.add_comm]
    rw [K.mul_comm (K.mul b U) a, ← K.mul_assoc a b U]
    congr 1
    rw [← K.mul_assoc a b, K.mul_assoc (K.mul a b) S U, K.mul_comm S U]
  rw [← e2]
  exact perm4' K _ _ _ _

end GKS

#print axioms GKS.pwR_add
#print axioms GKS.mono_mul
#print axioms GKS.sgn_pow_nn
#print axioms GKS.prodSum_nn
#print axioms GKS.len_fsOf
#print axioms GKS.link_int_nn
#print axioms GKS.len_zadd
#print axioms GKS.zero_add_le'
#print axioms GKS.gks1
#print axioms GKS.gks1'
#print axioms GKS.perm4'
#print axioms GKS.doubled_factor
