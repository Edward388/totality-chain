/-
  ClosureChain.lean
  Molecular chaos, the H theorem without logarithms, and local equilibrium (T20).

  Lean 4 core plus FTAChain, FluidChain and KineticChain. Proofs are
  hand-written terms and rewriting; no omega / simp / ring / decide /
  norm_num / linarith.

  The Kac version of the model: N particles carry velocities; at each step one
  ordered pair of distinct particles is chosen, every pair with the same
  weight (counting), and the pair collision `cc` is applied to it.

  Proved here:
    vsum_add, offDiag_full        sums over ordered pairs i ≠ j
    pair_counting                 Σ_{i≠j} G(v_i,v_j) + Σ_i G(v_i,v_i) = Σ_{a,b} n_a n_b G(a,b)
    diag_gain_loss                equal velocities: gain = loss
    kac_hierarchy                 exact, every N: the summed one-step gain and loss
                                  over all ordered pairs are the quadratic forms
                                  Σ n_a n_b gain, Σ n_a n_b loss
    tagged_product                product initial data: two tagged particles have
                                  f2(a,b) = f(a) f(b) exactly
    enc_complement, enc_bound     among (Q+1)^k step sequences, those that choose a
                                  fixed pair at least once number ≤ k (Q+1)^(k-1):
                                  a direct encounter has probability ≤ k/(Q+1)
    fact, W_ratio                 Π n'! · n_a n_b = Π n! · (n_c+1)(n_d+1): the ratio
                                  W'/W = n_a n_b / ((n_c+1)(n_d+1)) of microstate counts
    W_compare                     W' < W, W' = W, W' > W according to n_a n_b vs (n_c+1)(n_d+1)
    no_increase_at_balance        if n_a n_b = n_c n_d, a collision in either direction
                                  strictly lowers W: balance is a local maximum of W
    pressure_half                 for every distribution symmetric in (v_x, v_y):
                                  2 Σ χ v_x² h(e) = Σ χ e h(e)  (so Π_xx = E/2)
-/
import KineticChain

namespace ClosureChain
open FTAChain FluidChain KineticChain

/-! ## Sums over ordered pairs of particles -/

theorem vsum_add (f g : V → Nat) : ∀ M, vsum (fun u => f u + g u) M = vsum f M + vsum g M
  | [] => rfl
  | u :: us => by
    show f u + g u + vsum (fun u => f u + g u) us = f u + vsum f us + (g u + vsum g us)
    rw [vsum_add f g us]
    exact mid4 _ _ _ _

theorem vsum_ext (f g : V → Nat) (h : ∀ u, f u = g u) : ∀ M, vsum f M = vsum g M
  | [] => rfl
  | u :: us => by
    show f u + vsum f us = g u + vsum g us
    rw [h u, vsum_ext f g h us]

/-- `Σ_{i ≠ j} G(v_i, v_j)` over ordered pairs of positions in the list. -/
def offDiag (G : V → V → Nat) : List V → Nat
  | [] => 0
  | u :: us => vsum (fun w => G u w + G w u) us + offDiag G us

theorem regroup5 (A B C D E : Nat) : A + B + C + (D + E) = D + A + (B + (C + E)) := by
  rw [nadd_assoc A B C, nadd_assoc A (B + C), nadd_comm D A, nadd_assoc A D, ← nadd_assoc B C E,
    nadd_left_comm (B + C) D E]

theorem offDiag_full (G : V → V → Nat) :
    ∀ M, offDiag G M + vsum (fun u => G u u) M = vsum (fun u => vsum (G u) M) M
  | [] => rfl
  | u :: us => by
    show vsum (fun w => G u w + G w u) us + offDiag G us + (G u u + vsum (fun u => G u u) us)
      = (G u u + vsum (G u) us) + vsum (fun x => G x u + vsum (G x) us) us
    rw [vsum_add, vsum_add (fun x => G x u) (fun x => vsum (G x) us), ← offDiag_full G us]
    exact regroup5 _ _ _ _ _

/-- `Σ_{u ∈ M} h(u) = Σ_a h(a) n_a`. -/
theorem vsum_counts (h : V → Nat) (M : List V) : vsum h M = sumL (fun a => h a * cntV a M) allV :=
  (moment_cell h M).symm

/-- **Pair counting.** `Σ_{i≠j} G(v_i,v_j) + Σ_i G(v_i,v_i) = Σ_{a,b} n_a n_b G(a,b)`. -/
theorem pair_counting (G : V → V → Nat) (M : List V) :
    offDiag G M + vsum (fun u => G u u) M
      = sumL (fun a => sumL (fun b => G a b * cntV b M) allV * cntV a M) allV := by
  rw [offDiag_full, vsum_counts]
  exact sumL_ext _ _ (fun a => by rw [vsum_counts]) allV

/-- Gain and loss of velocity `v` when the pair `(a, b)` collides. -/
def gain (v a b : V) : Nat := cntV v (cc [a, b])
def loss (v a b : V) : Nat := cntV v [a, b]

theorem diag_gain_loss (v a : V) : gain v a a = loss v a a := by
  show cntV v (cc [a, a]) = cntV v [a, a]
  rw [same_velocity_no_coll]

/-- The quadratic form `Σ_{a,b} n_a n_b G(a,b)`. -/
def Q2 (G : V → V → Nat) (M : List V) : Nat :=
  sumL (fun a => sumL (fun b => G a b * cntV b M) allV * cntV a M) allV

/-- **The exact Kac hierarchy, every N.** Summed over all ordered pairs of
    distinct particles, `gain - loss` of every velocity equals the quadratic form
    in the occupation numbers:
    `Σ_{i≠j} gain + Q2(loss) = Σ_{i≠j} loss + Q2(gain)`.
    Divided by `N(N-1)`: the expected one-step change of `n_v` is
    `Σ_{a,b} n_a n_b (gain - loss) / (N(N-1))`, and its ensemble mean is written
    exactly with the pair distribution `f2(a,b) = E[n_a n_b] / (N(N-1))`. -/
theorem kac_hierarchy (v : V) (M : List V) :
    offDiag (gain v) M + Q2 (loss v) M = offDiag (loss v) M + Q2 (gain v) M := by
  have hg := pair_counting (gain v) M
  have hl := pair_counting (loss v) M
  have hd : vsum (fun u => gain v u u) M = vsum (fun u => loss v u u) M :=
    vsum_ext _ _ (fun u => diag_gain_loss v u) M
  show offDiag (gain v) M + Q2 (loss v) M = offDiag (loss v) M + Q2 (gain v) M
  rw [← show offDiag (gain v) M + vsum (fun u => gain v u u) M = Q2 (gain v) M from hg,
    ← show offDiag (loss v) M + vsum (fun u => loss v u u) M = Q2 (loss v) M from hl, hd,
    ← nadd_assoc, ← nadd_assoc, nadd_comm (offDiag (gain v) M) (offDiag (loss v) M)]

/-! ## Product initial data -/

theorem mul_right_comm'' (a b c : Nat) : a * b * c = a * c * b := by
  rw [nmul_assoc, nmul_comm b c, ← nmul_assoc]

theorem rearr4 (p q r t : Nat) : p * q * r * t = q * t * (p * r) := by
  rw [mul_right_comm'' p q r, nmul_assoc (p * r) q t, nmul_comm (p * r) (q * t)]

/-- **Two tagged particles of a product ensemble are independent.** With
    weights `w` for the first and second particle, the weight of
    `(v₁, v₂) = (a, b)` is `w a * w b`: `f2(a, b) = f(a) f(b)` exactly. -/
theorem tagged_product (w : V → Nat) (a b : V) :
    sumL (fun u => sumL (fun u' => w u * w u' * ind (vEq a u) * ind (vEq b u')) allV) allV
      = w a * w b := by
  have e1 : ∀ u, sumL (fun u' => w u * w u' * ind (vEq a u) * ind (vEq b u')) allV
      = w u * ind (vEq a u) * w b := fun u => by
    have e2 : sumL (fun u' => w u * w u' * ind (vEq a u) * ind (vEq b u')) allV
        = sumL (fun u' => w u' * ind (vEq b u') * (w u * ind (vEq a u))) allV :=
      sumL_ext _ _ (fun u' => rearr4 _ _ _ _) allV
    rw [e2, sumL_mul, pick, nmul_comm (w b)]
  rw [sumL_ext _ _ e1 allV, sumL_mul, pick]

/-! ## Direct encounters: a counting bound -/

/-- Number of sequences of `k` choices among `Q + 1` pairs that choose a fixed
    pair at least once. -/
def enc (Q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (Q + 1) ^ k + Q * enc Q k

/-- The complement: `enc + Q^k = (Q+1)^k` (sequences that never choose it number `Q^k`). -/
theorem enc_complement (Q : Nat) : ∀ k, enc Q k + Q ^ k = (Q + 1) ^ k
  | 0 => rfl
  | k + 1 => by
    show (Q + 1) ^ k + Q * enc Q k + Q ^ k * Q = (Q + 1) ^ k * (Q + 1)
    rw [nmul_comm (Q ^ k) Q, nadd_assoc, ← nleft_distrib, enc_complement Q k, nleft_distrib,
      nmul_one, nadd_comm ((Q + 1) ^ k), nmul_comm]

/-- **Direct-encounter bound.** `enc(k) · (Q+1) ≤ k · (Q+1)^k`: the probability
    that a fixed pair is chosen at least once in `k` steps is at most `k/(Q+1)`.
    With `Q + 1 = N(N-1)` ordered pairs and `k = tN` steps this is `≤ t/(N-1)`. -/
theorem enc_bound (Q : Nat) : ∀ k, enc Q k * (Q + 1) ≤ k * (Q + 1) ^ k
  | 0 => by
    show 0 * (Q + 1) ≤ 0 * 1
    rw [nzero_mul, nzero_mul]
    exact Nat.le_refl 0
  | k + 1 => by
    show ((Q + 1) ^ k + Q * enc Q k) * (Q + 1) ≤ (k + 1) * ((Q + 1) ^ k * (Q + 1))
    rw [nright_distrib, nmul_assoc Q, nsucc_mul]
    have h1 : Q * (enc Q k * (Q + 1)) ≤ Q * (k * (Q + 1) ^ k) := Nat.mul_le_mul_left Q (enc_bound Q k)
    have h2 : Q * (k * (Q + 1) ^ k) ≤ k * ((Q + 1) ^ k * (Q + 1)) := by
      rw [← nmul_assoc, nmul_comm Q k, nmul_assoc, nmul_comm ((Q + 1) ^ k) (Q + 1)]
      exact Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ (Nat.le_succ Q))
    rw [nadd_comm]
    exact Nat.add_le_add (Nat.le_trans h1 h2) (Nat.le_refl _)

/-! ## Microstate counts without logarithms -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem mul_right_comm' (a b c : Nat) : a * b * c = a * c * b := by
  rw [nmul_assoc, nmul_comm b c, ← nmul_assoc]

/-- **The ratio of microstate counts.** A collision `(a,b) → (c,d)` takes the
    occupations `(x+1, y+1, z, w)` to `(x, y, z+1, w+1)`. With `W = N!/Π n!`,
    `Π n'! · (x+1)(y+1) = Π n! · (z+1)(w+1)`, i.e.
    `W'/W = n_a n_b / ((n_c+1)(n_d+1))`, an exact rational number. -/
theorem W_ratio (x y z w : Nat) :
    fact x * fact y * fact (z + 1) * fact (w + 1) * ((x + 1) * (y + 1))
      = fact (x + 1) * fact (y + 1) * fact z * fact w * ((z + 1) * (w + 1)) := by
  show fact x * fact y * ((z + 1) * fact z) * ((w + 1) * fact w) * ((x + 1) * (y + 1))
      = (x + 1) * fact x * ((y + 1) * fact y) * fact z * fact w * ((z + 1) * (w + 1))
  rw [nmul_assoc (fact x * fact y), mul_right_comm' (fact x * fact y), mmid4 (fact x) (fact y),
    nmul_comm (fact x) (x + 1), nmul_comm (fact y) (y + 1),
    nmul_assoc ((x + 1) * fact x * ((y + 1) * fact y)) (fact z) (fact w),
    nmul_assoc ((x + 1) * fact x * ((y + 1) * fact y)) (fact z * fact w),
    mmid4 (fact z) (fact w) (z + 1) (w + 1), nmul_comm (fact z) (z + 1), nmul_comm (fact w) (w + 1)]

theorem lt_irrefl' (n : Nat) : ¬ n < n := Nat.lt_irrefl n

/-- **Comparing W.** If `D' X = D Y` with `D = Π n!`, `D' = Π n'!` and `D > 0`,
    then `X < Y` forces `D < D'` (so `W' < W`). -/
theorem W_compare (D D' X Y : Nat) (hD : 0 < D) (h : D' * X = D * Y) (hXY : X < Y) : D < D' := by
  cases Nat.lt_or_ge D D' with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : D' * X ≤ D * X := Nat.mul_le_mul_right X hge
    have h2 : D * X < D * Y := Nat.mul_lt_mul_of_pos_left hXY hD
    exact absurd (h ▸ Nat.lt_of_le_of_lt h1 h2) (lt_irrefl' _)

theorem lt_succ_prod (z w : Nat) : z * w < (z + 1) * (w + 1) := by
  rw [nsucc_mul, nleft_distrib, nmul_one]
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right (z * w) z) (Nat.le_add_right _ w))

theorem pos_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_le_mul ha hb

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => pos_mul (Nat.zero_lt_succ n) (fact_pos n)

/-- **Balance is a local maximum of W.** Let the occupations of `a, b, c, d` be
    `x+1, y+1, z+1, w+1` with `n_a n_b = n_c n_d`. The collision
    `(a,b) → (c,d)` makes the product of factorials strictly larger, i.e. W
    strictly smaller; so does the reverse collision `(c,d) → (a,b)`.
    (The factorials of the other velocities are a common factor.) -/
theorem no_increase_at_balance (x y z w : Nat)
    (hbal : (x + 1) * (y + 1) = (z + 1) * (w + 1)) :
    fact (x + 1) * fact (y + 1) * fact (z + 1) * fact (w + 1)
        < fact x * fact y * fact (z + 1 + 1) * fact (w + 1 + 1) ∧
    fact (z + 1) * fact (w + 1) * fact (x + 1) * fact (y + 1)
        < fact z * fact w * fact (x + 1 + 1) * fact (y + 1 + 1) := by
  constructor
  · apply W_compare _ _ ((x + 1) * (y + 1)) ((z + 1 + 1) * (w + 1 + 1))
      (pos_mul (pos_mul (pos_mul (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _))
      (W_ratio x y (z + 1) (w + 1))
    rw [hbal]
    exact lt_succ_prod (z + 1) (w + 1)
  · apply W_compare _ _ ((z + 1) * (w + 1)) ((x + 1 + 1) * (y + 1 + 1))
      (pos_mul (pos_mul (pos_mul (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _))
      (W_ratio z w (x + 1) (y + 1))
    rw [← hbal]
    exact lt_succ_prod (x + 1) (y + 1)

/-! ## Local equilibrium: the pressure is half the energy -/

def allC : List C3 := [.m, .z, .p]

/-- **Isotropy.** For every weight `χ` symmetric in the two components and every
    function `h` of the energy:
    `2 Σ_{a,b} χ(a,b) a² h(a²+b²) = Σ_{a,b} χ(a,b) (a²+b²) h(a²+b²)`.
    With `h = 1` and `χ = δf` this is `Π_xx = E/2`; with `h(e) = e` it gives the
    energy flux used in the sound speed. -/
theorem pressure_half (χ : C3 → C3 → Nat) (hs : ∀ a b, χ a b = χ b a) (h : Nat → Nat) :
    2 * sumL (fun a => sumL (fun b => χ a b * sq a * h (sq a + sq b)) allC) allC
      = sumL (fun a => sumL (fun b => χ a b * (sq a + sq b) * h (sq a + sq b)) allC) allC := by
  have split : sumL (fun a => sumL (fun b => χ a b * (sq a + sq b) * h (sq a + sq b)) allC) allC
      = sumL (fun a => sumL (fun b => χ a b * sq a * h (sq a + sq b)) allC) allC
        + sumL (fun a => sumL (fun b => χ a b * sq b * h (sq a + sq b)) allC) allC := by
    rw [← sumL_add]
    refine sumL_ext _ _ (fun a => ?_) allC
    rw [← sumL_add]
    refine sumL_ext _ _ (fun b => ?_) allC
    rw [nleft_distrib, nright_distrib]
  have swap : sumL (fun a => sumL (fun b => χ a b * sq b * h (sq a + sq b)) allC) allC
      = sumL (fun a => sumL (fun b => χ a b * sq a * h (sq a + sq b)) allC) allC := by
    rw [sumL_swap]
    refine sumL_ext _ _ (fun b => sumL_ext _ _ (fun a => ?_) allC) allC
    rw [hs a b, nadd_comm (sq a) (sq b)]
  rw [split, swap, Nat.two_mul]

end ClosureChain

#print axioms ClosureChain.vsum_add
#print axioms ClosureChain.vsum_ext
#print axioms ClosureChain.regroup5
#print axioms ClosureChain.offDiag_full
#print axioms ClosureChain.vsum_counts
#print axioms ClosureChain.pair_counting
#print axioms ClosureChain.diag_gain_loss
#print axioms ClosureChain.kac_hierarchy
#print axioms ClosureChain.mul_right_comm''
#print axioms ClosureChain.rearr4
#print axioms ClosureChain.tagged_product
#print axioms ClosureChain.enc_complement
#print axioms ClosureChain.enc_bound
#print axioms ClosureChain.mul_right_comm'
#print axioms ClosureChain.W_ratio
#print axioms ClosureChain.lt_irrefl'
#print axioms ClosureChain.W_compare
#print axioms ClosureChain.lt_succ_prod
#print axioms ClosureChain.pos_mul
#print axioms ClosureChain.fact_pos
#print axioms ClosureChain.no_increase_at_balance
#print axioms ClosureChain.pressure_half
