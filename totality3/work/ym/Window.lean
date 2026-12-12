/-
  ym/Window — T45, G44-L1 (ii-a): window sums P(c,ℓ) = Σ_{i<ℓ} Y_{c+2i} and the exact recursion
    Δ(d,ℓ+1) = Δ(d,ℓ) + Σ_{i≤ℓ} D(d+2i, d+2ℓ+1),
    Δ(d,ℓ) = P(d+1,ℓ+1)P(d+1,ℓ) − P(d,ℓ+1)P(d+2,ℓ),
    D(x,y) = (Y_y + Y_{y+2})Y_{x+1} − (Y_x + Y_{x+2})Y_{y+1}   (= 2Y_{x+1}Y_{y+1}(v_y − v_x)).
  So if v is nondecreasing (D(x,y) ≥ 0 for x ≤ y) then Δ ≥ 0: the row ratio Ψ_{n+1}(a)/Ψ_n(a) of the bond-moving
  product is nondecreasing in a, for every n. Lean 4 core only, no axioms.
-/
import ym.L1Zero

namespace Window

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def P (Y : Nat → R) (c ℓ : Nat) : R := sumN K (fun i => Y (c + 2 * i)) ℓ

def Dl (Y : Nat → R) (x y : Nat) : R :=
  K.add (K.mul (K.add (Y y) (Y (y + 2))) (Y (x + 1))) (K.neg (K.mul (K.add (Y x) (Y (x + 2))) (Y (y + 1))))

def Del (Y : Nat → R) (d ℓ : Nat) : R :=
  K.add (K.mul (P K Y (d + 1) (ℓ + 1)) (P K Y (d + 1) ℓ)) (K.neg (K.mul (P K Y d (ℓ + 1)) (P K Y (d + 2) ℓ)))

theorem P_succ (Y : Nat → R) (c ℓ : Nat) : P K Y c (ℓ + 1) = K.add (P K Y c ℓ) (Y (c + 2 * ℓ)) := rfl

theorem P_shift (Y : Nat → R) (d ℓ : Nat) : P K Y d (ℓ + 1) = K.add (Y d) (P K Y (d + 2) ℓ) := by
  unfold P; rw [sumN_shift]
  congr 1
  exact sumN_ext K _ _ (fun i => by rw [show d + 2 * (i + 1) = d + 2 + 2 * i by lib_nat]) ℓ

/-- closed form of the inner sum -/
theorem inner_sum (Y : Nat → R) (d z : Nat) : ∀ ℓ,
    sumN K (fun i => Dl K Y (d + 2 * i) z) ℓ
      = K.add (K.mul (K.add (Y z) (Y (z + 2))) (P K Y (d + 1) ℓ)) (K.neg (K.mul (Y (z + 1)) (K.add (P K Y d ℓ) (P K Y (d + 2) ℓ))))
  | 0 => by show K.zero = K.add (K.mul _ K.zero) (K.neg (K.mul _ (K.add K.zero K.zero))); lib_ring
  | ℓ + 1 => by
    show K.add (sumN K (fun i => Dl K Y (d + 2 * i) z) ℓ) (Dl K Y (d + 2 * ℓ) z) = _
    rw [inner_sum Y d z ℓ, P_succ, P_succ, P_succ]
    unfold Dl
    rw [show d + 2 * ℓ + 1 = d + 1 + 2 * ℓ by lib_nat, show d + 2 * ℓ + 2 = d + 2 + 2 * ℓ by lib_nat]
    lib_ring

theorem Del_zero (Y : Nat → R) (d : Nat) : Del K Y d 0 = K.zero := by
  show K.add (K.mul (P K Y (d + 1) 1) K.zero) (K.neg (K.mul (P K Y d 1) K.zero)) = K.zero; lib_ring

/-- **the recursion** -/
theorem Del_succ (Y : Nat → R) (d ℓ : Nat) :
    Del K Y d (ℓ + 1) = K.add (Del K Y d ℓ) (sumN K (fun i => Dl K Y (d + 2 * i) (d + 2 * ℓ + 1)) (ℓ + 1)) := by
  rw [inner_sum]
  unfold Del
  rw [P_succ K Y (d + 1) (ℓ + 1), P_succ K Y d (ℓ + 1), P_succ K Y (d + 1) ℓ, P_succ K Y (d + 2) ℓ, P_shift K Y d ℓ]
  rw [show d + 1 + 2 * (ℓ + 1) = d + 2 * ℓ + 1 + 2 by lib_nat, show d + 2 * (ℓ + 1) = d + 2 * ℓ + 1 + 1 by lib_nat,
    show d + 1 + 2 * ℓ = d + 2 * ℓ + 1 by lib_nat, show d + 2 + 2 * ℓ = d + 2 * ℓ + 1 + 1 by lib_nat]
  lib_ring

/-- D(x, x+k) ≥ 0 from v nondecreasing -/
theorem dl_nn (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (hYne : ∀ j, Y (j + 1) ≠ K.zero)
    (hv : ∀ m, HalfRatio.VV K O Y m) (x : Nat) : ∀ k, O.le K.zero (Dl K Y x (x + k))
  | 0 => by unfold Dl; rw [Nat.add_zero, show K.add (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + 1))) (K.neg (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + 1)))) = K.zero by lib_ring]; exact O.le_refl _
  | k + 1 => by
    have ih := dl_nn F Y hY hYne hv x k
    have h2 := HeatV.sub_nn K O _ _ (hv (x + k))
    unfold Dl at *
    -- A_x B_{x+k} ≤ A_{x+k} B_x and A_{x+k} B_{x+k+1} ≤ A_{x+k+1} B_{x+k}
    have i1 : O.le (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + k + 1))) (K.mul (K.add (Y (x + k)) (Y (x + k + 2))) (Y (x + 1))) := by
      have := O.add_le_add _ _ _ _ ih (O.le_refl (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + k + 1))))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
    have i2 : O.le (K.mul (K.add (Y (x + k)) (Y (x + k + 2))) (Y (x + k + 2))) (K.mul (K.add (Y (x + k + 1)) (Y (x + k + 3))) (Y (x + k + 1))) := hv (x + k)
    apply HeatV.sub_nn K O
    rw [show x + (k + 1) = x + k + 1 from rfl, show x + k + 1 + 1 = x + k + 2 from rfl, show x + k + 1 + 2 = x + k + 3 from rfl]
    apply GridQ.cancel K O F (Y (x + k + 1)) _ _ (hY _) (hYne (x + k))
    have s1 := O.mul_le_mul_right _ _ _ i1 (hY (x + k + 2))
    have s2 := O.mul_le_mul_right _ _ _ i2 (hY (x + 1))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

/-- **row-ratio monotonicity**: Δ(d, ℓ) ≥ 0 for every window length -/
theorem Del_nn (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (hYne : ∀ j, Y (j + 1) ≠ K.zero)
    (hv : ∀ m, HalfRatio.VV K O Y m) (d : Nat) : ∀ ℓ, O.le K.zero (Del K Y d ℓ)
  | 0 => by rw [Del_zero]; exact O.le_refl _
  | ℓ + 1 => by
    rw [Del_succ]
    have ih := Del_nn F Y hY hYne hv d ℓ
    have hs : ∀ n, n ≤ ℓ + 1 → O.le K.zero (sumN K (fun i => Dl K Y (d + 2 * i) (d + 2 * ℓ + 1)) n) := by
      intro n; induction n with
      | zero => intro _; exact O.le_refl _
      | succ n ihn =>
        intro hn
        have hi : d + 2 * n ≤ d + 2 * ℓ + 1 := by
          have : n ≤ ℓ := Nat.le_of_succ_le_succ hn
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 this) d) (Nat.le_succ _)
        have ⟨k, e⟩ := L1Zero.ex_add _ _ hi
        have t := dl_nn K O F Y hY hYne hv (d + 2 * n) k
        rw [← e] at t
        have := O.add_le_add _ _ _ _ (ihn (Nat.le_of_succ_le hn)) t
        rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    have := O.add_le_add _ _ _ _ ih (hs (ℓ + 1) (Nat.le_refl _))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

/-- **heat kernel**: for every window length the row ratio of the bond-moving product is nondecreasing -/
theorem heat_Del_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le (pwR K q 2) K.one)
    (hYne : ∀ j, HalfRatio.Yh K q j ≠ K.zero) (d ℓ : Nat) : O.le K.zero (Del K (HalfRatio.Yh K q) d ℓ) :=
  Del_nn K O F (HalfRatio.Yh K q) (fun j => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O q hq0 h1 _)) (fun j => hYne (j + 1))
    (HalfRatio.heat_VV K O h1 q hq0 hq1) d ℓ

/-- **prefix sums inherit a nondecreasing ratio**: if r_j p_{j+1} ≤ r_{j+1} p_j for all j (p ≥ 0) then
  (Σ_{j<N} r_j) p_N ≤ r_N (Σ_{j<N} p_j)  and  (Σ_{j<N} r)(Σ_{j<N+1} p) ≤ (Σ_{j<N+1} r)(Σ_{j<N} p) -/
theorem head_vs_next (F : OField.OF K O) (r p : Nat → R) (hp : ∀ j, O.le K.zero (p j)) (hpne : ∀ j, p j ≠ K.zero)
    (h : ∀ j, O.le (K.mul (r j) (p (j + 1))) (K.mul (r (j + 1)) (p j))) :
    ∀ N, O.le (K.mul (sumN K r N) (p N)) (K.mul (r N) (sumN K p N))
  | 0 => by show O.le (K.mul K.zero (p 0)) (K.mul (r 0) K.zero); rw [K.mul_comm K.zero, DetChain.mul_zero, DetChain.mul_zero]; exact O.le_refl _
  | N + 1 => by
    have ih := head_vs_next F r p hp hpne h N
    show O.le (K.mul (K.add (sumN K r N) (r N)) (p (N + 1))) (K.mul (r (N + 1)) (K.add (sumN K p N) (p N)))
    apply GridQ.cancel K O F (p N) _ _ (hp N) (hpne N)
    have hS : O.le K.zero (sumN K p N) := by
      have : ∀ k, O.le K.zero (sumN K p k) := by
        intro k; induction k with
        | zero => exact O.le_refl _
        | succ k ihk => have := O.add_le_add _ _ _ _ ihk (hp k); rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
      exact this N
    have s1 := O.mul_le_mul_right _ _ _ ih (hp (N + 1))
    have s2 := O.mul_le_mul_right _ _ _ (h N) (hS)
    have s3 := O.mul_le_mul_right _ _ _ (h N) (hp N)
    have s := O.add_le_add _ _ _ _ (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) s2)) s3
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

theorem head_mono (F : OField.OF K O) (r p : Nat → R) (hp : ∀ j, O.le K.zero (p j)) (hpne : ∀ j, p j ≠ K.zero)
    (h : ∀ j, O.le (K.mul (r j) (p (j + 1))) (K.mul (r (j + 1)) (p j))) (N : Nat) :
    O.le (K.mul (sumN K r N) (sumN K p (N + 1))) (K.mul (sumN K r (N + 1)) (sumN K p N)) := by
  have t := head_vs_next K O F r p hp hpne h N
  show O.le (K.mul (sumN K r N) (K.add (sumN K p N) (p N))) (K.mul (K.add (sumN K r N) (r N)) (sumN K p N))
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (sumN K r N) (sumN K p N))) t
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- truncated version: Y positive below L and zero from L on -/
theorem dl_nn_t (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (L : Nat)
    (hpos : ∀ j, j + 1 < L → Y (j + 1) ≠ K.zero) (hz : ∀ j, L ≤ j → Y j = K.zero)
    (hv : ∀ m, HalfRatio.VV K O Y m) (x : Nat) : ∀ k, O.le K.zero (Dl K Y x (x + k))
  | 0 => by unfold Dl; rw [Nat.add_zero, show K.add (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + 1))) (K.neg (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + 1)))) = K.zero by lib_ring]; exact O.le_refl _
  | k + 1 => by
    cases Nat.lt_or_ge (x + k + 2) L with
    | inr hge =>
      unfold Dl
      rw [show x + (k + 1) + 1 = x + k + 2 from rfl, hz (x + k + 2) hge]
      rw [show K.add (K.mul (K.add (Y (x + (k + 1))) (Y (x + (k + 1) + 2))) (Y (x + 1))) (K.neg (K.mul (K.add (Y x) (Y (x + 2))) K.zero))
        = K.mul (K.add (Y (x + (k + 1))) (Y (x + (k + 1) + 2))) (Y (x + 1)) by lib_ring]
      have := O.add_le_add _ _ _ _ (hY (x + (k + 1))) (hY (x + (k + 1) + 2))
      rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
      exact O.mul_nonneg _ _ this (hY _)
    | inl hlt =>
      have ih := dl_nn_t F Y hY L hpos hz hv x k
      unfold Dl at *
      have i1 : O.le (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + k + 1))) (K.mul (K.add (Y (x + k)) (Y (x + k + 2))) (Y (x + 1))) := by
        have := O.add_le_add _ _ _ _ ih (O.le_refl (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + k + 1))))
        refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
      have i2 : O.le (K.mul (K.add (Y (x + k)) (Y (x + k + 2))) (Y (x + k + 2))) (K.mul (K.add (Y (x + k + 1)) (Y (x + k + 3))) (Y (x + k + 1))) := hv (x + k)
      apply HeatV.sub_nn K O
      rw [show x + (k + 1) = x + k + 1 from rfl, show x + k + 1 + 1 = x + k + 2 from rfl, show x + k + 1 + 2 = x + k + 3 from rfl]
      apply GridQ.cancel K O F (Y (x + k + 1)) _ _ (hY _) (hpos (x + k) (Nat.lt_trans (Nat.lt_succ_self _) hlt))
      have s1 := O.mul_le_mul_right _ _ _ i1 (hY (x + k + 2))
      have s2 := O.mul_le_mul_right _ _ _ i2 (hY (x + 1))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
        (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

theorem Del_nn_t (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (L : Nat)
    (hpos : ∀ j, j + 1 < L → Y (j + 1) ≠ K.zero) (hz : ∀ j, L ≤ j → Y j = K.zero)
    (hv : ∀ m, HalfRatio.VV K O Y m) (d : Nat) : ∀ ℓ, O.le K.zero (Del K Y d ℓ)
  | 0 => by rw [Del_zero]; exact O.le_refl _
  | ℓ + 1 => by
    rw [Del_succ]
    have ih := Del_nn_t F Y hY L hpos hz hv d ℓ
    have hs : ∀ n, n ≤ ℓ + 1 → O.le K.zero (sumN K (fun i => Dl K Y (d + 2 * i) (d + 2 * ℓ + 1)) n) := by
      intro n; induction n with
      | zero => intro _; exact O.le_refl _
      | succ n ihn =>
        intro hn
        have hi : d + 2 * n ≤ d + 2 * ℓ + 1 := by
          have : n ≤ ℓ := Nat.le_of_succ_le_succ hn
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 this) d) (Nat.le_succ _)
        have ⟨k, e⟩ := L1Zero.ex_add _ _ hi
        have t := dl_nn_t K O F Y hY L hpos hz hv (d + 2 * n) k
        rw [← e] at t
        have := O.add_le_add _ _ _ _ (ihn (Nat.le_of_succ_le hn)) t
        rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    have := O.add_le_add _ _ _ _ ih (hs (ℓ + 1) (Nat.le_refl _))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

end Window

#print axioms Window.P_shift
#print axioms Window.inner_sum
#print axioms Window.Del_succ
#print axioms Window.dl_nn
#print axioms Window.Del_nn
#print axioms Window.heat_Del_nn
#print axioms Window.head_vs_next
#print axioms Window.head_mono
#print axioms Window.dl_nn_t
#print axioms Window.Del_nn_t
#print axioms Window.P_succ
#print axioms Window.Del_zero
