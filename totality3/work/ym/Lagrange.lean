/-
  ym/Lagrange — T45, G44 (A) building block: Lagrange's identity for finite sums,
    (Σ f²)(Σ g²) − (Σ f g)² = Σ_{i<j} (f_i g_j − f_j g_i)²,
  the 2×2 Cauchy–Binet formula behind the D·D decompositions (D(x,y) = X_x Z_y − X_y Z_x). Lean 4 core only, no axioms.
-/
import ym.HeatClass

namespace Lagrange

open YMChain QBinom

variable {R : Type} (K : DetChain.CRing R)

def minor (f g : Nat → R) (i j : Nat) : R := K.add (K.mul (f i) (g j)) (K.neg (K.mul (f j) (g i)))

/-- Σ_{j<N} Σ_{i<j} minor(i,j)² -/
def msq (f g : Nat → R) (N : Nat) : R :=
  sumN K (fun j => sumN K (fun i => K.mul (minor K f g i j) (minor K f g i j)) j) N

theorem sum3 (p q r : Nat → R) (a b c : R) : ∀ N,
    sumN K (fun i => K.add (K.add (K.mul a (p i)) (K.mul b (q i))) (K.neg (K.mul c (r i)))) N
      = K.add (K.add (K.mul a (sumN K p N)) (K.mul b (sumN K q N))) (K.neg (K.mul c (sumN K r N)))
  | 0 => by show K.zero = K.add (K.add (K.mul a K.zero) (K.mul b K.zero)) (K.neg (K.mul c K.zero)); lib_ring
  | N + 1 => by
    show K.add (sumN K _ N) (K.add (K.add (K.mul a (p N)) (K.mul b (q N))) (K.neg (K.mul c (r N))))
      = K.add (K.add (K.mul a (K.add (sumN K p N) (p N))) (K.mul b (K.add (sumN K q N) (q N)))) (K.neg (K.mul c (K.add (sumN K r N) (r N))))
    rw [sum3 p q r a b c N]; lib_ring

theorem lagrange (f g : Nat → R) : ∀ N,
    K.add (K.mul (sumN K (fun i => K.mul (f i) (f i)) N) (sumN K (fun i => K.mul (g i) (g i)) N))
      (K.neg (K.mul (sumN K (fun i => K.mul (f i) (g i)) N) (sumN K (fun i => K.mul (f i) (g i)) N)))
      = msq K f g N
  | 0 => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | N + 1 => by
    have ih := lagrange f g N
    unfold msq at *
    show K.add (K.mul (K.add (sumN K (fun i => K.mul (f i) (f i)) N) (K.mul (f N) (f N)))
        (K.add (sumN K (fun i => K.mul (g i) (g i)) N) (K.mul (g N) (g N))))
      (K.neg (K.mul (K.add (sumN K (fun i => K.mul (f i) (g i)) N) (K.mul (f N) (g N)))
        (K.add (sumN K (fun i => K.mul (f i) (g i)) N) (K.mul (f N) (g N)))))
      = K.add (sumN K (fun j => sumN K (fun i => K.mul (minor K f g i j) (minor K f g i j)) j) N)
          (sumN K (fun i => K.mul (minor K f g i N) (minor K f g i N)) N)
    rw [← ih]
    have e : sumN K (fun i => K.mul (minor K f g i N) (minor K f g i N)) N
        = K.add (K.add (K.mul (K.mul (g N) (g N)) (sumN K (fun i => K.mul (f i) (f i)) N))
            (K.mul (K.mul (f N) (f N)) (sumN K (fun i => K.mul (g i) (g i)) N)))
          (K.neg (K.mul (K.add (K.mul (f N) (g N)) (K.mul (f N) (g N))) (sumN K (fun i => K.mul (f i) (g i)) N))) := by
      rw [← sum3]
      exact sumN_ext K _ _ (fun i => by unfold minor; lib_ring) N
    rw [e]; lib_ring

/-- **telescoping of same-width v-monotonicity atoms**: with Dl Y x y = (Y_y + Y_{y+2})Y_{x+1} − (Y_x + Y_{x+2})Y_{y+1},
  Σ_{i ≤ M} Dl Y (x+i) (x+w+i) = (Y_{x+1}Y_{x+w} − Y_x Y_{x+w+1}) − (Y_{x+M+2}Y_{x+w+M+1} − Y_{x+M+1}Y_{x+w+M+2}) -/
theorem tel (Y : Nat → R) (x w : Nat) : ∀ M,
    sumN K (fun i => Window.Dl K Y (x + i) (x + w + i)) (M + 1)
      = K.add (K.add (K.mul (Y (x + 1)) (Y (x + w))) (K.neg (K.mul (Y x) (Y (x + w + 1)))))
          (K.neg (K.add (K.mul (Y (x + M + 2)) (Y (x + w + M + 1))) (K.neg (K.mul (Y (x + M + 1)) (Y (x + w + M + 2))))))
  | 0 => by
    show K.add K.zero (K.add (K.mul (K.add (Y (x + w)) (Y (x + w + 2))) (Y (x + 1)))
        (K.neg (K.mul (K.add (Y x) (Y (x + 2))) (Y (x + w + 1)))))
      = K.add (K.add (K.mul (Y (x + 1)) (Y (x + w))) (K.neg (K.mul (Y x) (Y (x + w + 1)))))
          (K.neg (K.add (K.mul (Y (x + 2)) (Y (x + w + 1))) (K.neg (K.mul (Y (x + 1)) (Y (x + w + 2))))))
    lib_ring
  | M + 1 => by
    show K.add (sumN K (fun i => Window.Dl K Y (x + i) (x + w + i)) (M + 1)) (Window.Dl K Y (x + (M + 1)) (x + w + (M + 1))) = _
    rw [tel Y x w M]
    show K.add (K.add (K.add (K.mul (Y (x + 1)) (Y (x + w))) (K.neg (K.mul (Y x) (Y (x + w + 1)))))
          (K.neg (K.add (K.mul (Y (x + M + 2)) (Y (x + w + M + 1))) (K.neg (K.mul (Y (x + M + 1)) (Y (x + w + M + 2)))))))
        (K.add (K.mul (K.add (Y (x + w + M + 1)) (Y (x + w + M + 3))) (Y (x + M + 2)))
          (K.neg (K.mul (K.add (Y (x + M + 1)) (Y (x + M + 3))) (Y (x + w + M + 2)))))
      = K.add (K.add (K.mul (Y (x + 1)) (Y (x + w))) (K.neg (K.mul (Y x) (Y (x + w + 1)))))
          (K.neg (K.add (K.mul (Y (x + M + 3)) (Y (x + w + M + 2))) (K.neg (K.mul (Y (x + M + 2)) (Y (x + w + M + 3))))))
    lib_ring

/-- with finite support (Y_t = 0 for t ≥ L) the telescoped tail is the shifted minor: for x + M + 1 ≥ L,
  Σ_{i ≤ M} Dl Y (x+i) (x+w+i) = Y_{x+1}Y_{x+w} − Y_x Y_{x+w+1} -/
theorem tail_minor (Y : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → Y t = K.zero) (x w M : Nat) (hM : L ≤ x + M + 1) :
    sumN K (fun i => Window.Dl K Y (x + i) (x + w + i)) (M + 1)
      = K.add (K.mul (Y (x + 1)) (Y (x + w))) (K.neg (K.mul (Y x) (Y (x + w + 1)))) := by
  rw [tel, hz (x + M + 1) hM, hz (x + M + 2) (Nat.le_trans hM (Nat.le_succ _))]
  lib_ring

variable (O : ORing K)

/-- if every atom on the diagonal is ≥ 0 the tail dominates the first atom: (Σ D)² ≥ D₀² -/
theorem tail_sq_ge (Y : Nat → R) (x w M : Nat) (hD : ∀ i, O.le K.zero (Window.Dl K Y (x + i) (x + w + i))) :
    O.le (K.mul (Window.Dl K Y x (x + w)) (Window.Dl K Y x (x + w)))
      (K.mul (sumN K (fun i => Window.Dl K Y (x + i) (x + w + i)) (M + 1)) (sumN K (fun i => Window.Dl K Y (x + i) (x + w + i)) (M + 1))) := by
  have first : O.le (Window.Dl K Y x (x + w)) (sumN K (fun i => Window.Dl K Y (x + i) (x + w + i)) (M + 1)) := by
    have := L1Full.term_le_sum K O (fun i => Window.Dl K Y (x + i) (x + w + i)) hD (M + 1) 0 (Nat.zero_lt_succ _)
    exact this
  exact DecVV.sq_mono K O _ _ (hD 0) first

theorem sum_le_lt (f g : Nat → R) : ∀ N, (∀ j, j < N → O.le (f j) (g j)) → O.le (sumN K f N) (sumN K g N)
  | 0, _ => O.le_refl _
  | N + 1, h => O.add_le_add _ _ _ _ (sum_le_lt f g N (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self N)))) (h N (Nat.lt_succ_self N))

/-- **n = 0 core**: with finite support and all diagonal atoms Dl Y a (a+k) ≥ 0, the minors of (Y, Y₊₁) dominate those of
  (Y₊₁, Y + Y₊₂) pairwise, hence the Lagrange sums compare -/
theorem core0 (Y : Nat → R) (L N : Nat) (hz : ∀ t, L ≤ t → Y t = K.zero) (hN : L ≤ N)
    (hD : ∀ a k, O.le K.zero (Window.Dl K Y a (a + k))) :
    O.le (msq K (fun i => Y (i + 1)) (fun i => K.add (Y i) (Y (i + 2))) N) (msq K Y (fun i => Y (i + 1)) N) := by
  unfold msq
  apply L1Zero.sum_le K O
  intro j
  apply sum_le_lt K O
  intro i hij
  have ⟨w, hw⟩ := L1Zero.ex_add i j (Nat.le_of_lt hij)
  subst hw
  have t := tail_sq_ge K O Y i w N (fun k => by rw [show i + w + k = i + k + w by lib_nat]; exact hD (i + k) w)
  have tm := tail_minor K Y L hz i w N (Nat.le_trans hN (Nat.le_trans (Nat.le_add_left N i) (Nat.le_succ _)))
  rw [tm] at t
  show O.le (K.mul (K.add (K.mul (Y (i + 1)) (K.add (Y (i + w)) (Y (i + w + 2)))) (K.neg (K.mul (Y (i + w + 1)) (K.add (Y i) (Y (i + 2))))))
      (K.add (K.mul (Y (i + 1)) (K.add (Y (i + w)) (Y (i + w + 2)))) (K.neg (K.mul (Y (i + w + 1)) (K.add (Y i) (Y (i + 2)))))))
    (K.mul (K.add (K.mul (Y i) (Y (i + w + 1))) (K.neg (K.mul (Y (i + w)) (Y (i + 1)))))
      (K.add (K.mul (Y i) (Y (i + w + 1))) (K.neg (K.mul (Y (i + w)) (Y (i + 1))))))
  have dl : Window.Dl K Y i (i + w) = K.add (K.mul (K.add (Y (i + w)) (Y (i + w + 2))) (Y (i + 1))) (K.neg (K.mul (K.add (Y i) (Y (i + 2))) (Y (i + w + 1)))) := rfl
  rw [dl] at t
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- **n = 0 inequality in sum form**: (ΣX²)(ΣZ²) − (ΣXZ)² ≤ (ΣY²)(ΣX²) − (ΣYX)², X_i = Y_{i+1}, Z_i = Y_i + Y_{i+2} -/
theorem core0_sums (Y : Nat → R) (L N : Nat) (hz : ∀ t, L ≤ t → Y t = K.zero) (hN : L ≤ N)
    (hD : ∀ a k, O.le K.zero (Window.Dl K Y a (a + k))) :
    O.le (K.add (K.mul (sumN K (fun i => K.mul (Y (i + 1)) (Y (i + 1))) N) (sumN K (fun i => K.mul (K.add (Y i) (Y (i + 2))) (K.add (Y i) (Y (i + 2)))) N))
        (K.neg (K.mul (sumN K (fun i => K.mul (Y (i + 1)) (K.add (Y i) (Y (i + 2)))) N) (sumN K (fun i => K.mul (Y (i + 1)) (K.add (Y i) (Y (i + 2)))) N))))
      (K.add (K.mul (sumN K (fun i => K.mul (Y i) (Y i)) N) (sumN K (fun i => K.mul (Y (i + 1)) (Y (i + 1))) N))
        (K.neg (K.mul (sumN K (fun i => K.mul (Y i) (Y (i + 1))) N) (sumN K (fun i => K.mul (Y i) (Y (i + 1))) N)))) := by
  rw [lagrange K (fun i => Y (i + 1)) (fun i => K.add (Y i) (Y (i + 2))) N, lagrange K Y (fun i => Y (i + 1)) N]
  exact core0 K O Y L N hz hN hD

end Lagrange

#print axioms Lagrange.lagrange
#print axioms Lagrange.sum3
#print axioms Lagrange.tel
#print axioms Lagrange.tail_minor
#print axioms Lagrange.tail_sq_ge
#print axioms Lagrange.core0
#print axioms Lagrange.core0_sums
