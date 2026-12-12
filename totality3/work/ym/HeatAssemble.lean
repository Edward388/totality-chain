/-
  ym/HeatAssemble — T45, G44a (assembly, part 1): truncation-exact upper bound
    C_n(L) ≤ (1+3Q⁶) Σ_{j,k<L} δ(k, |n−j|) H_j H_k,
  and the pointwise split δ(k, |n−j|) ≤ δ(j+k, n) + D(j,k) (D: the pairs (k'+1+n, k'+1), j > n).
  Lean 4 core only, no axioms.
-/
import ym.HeatNat
import ym.HeatMatch
import ym.AbelLR
import ym.HeatStepQ6

namespace HeatAssemble

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 CgSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem inner2 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one) (j n L : Nat) :
    O.le (sumN K (fun k => K.mul (cN K (Fusion.cg j k n)) (hH K Q k)) L)
      (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (hH K Q k)) L)) := by
  have hHn := hH_nn K O h1 Q hQ0
  have f0 : O.le K.zero (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (AreaLower.pw_nn K O Q hQ0 h1 6))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  cases Nat.lt_or_ge (dist j n) L with
  | inl h =>
    rw [dsum_eq K (hH K Q) (dist j n) L h]
    exact HeatUpper.inner K O h1 Q hQ0 hQ1 h6 j n L
  | inr h =>
    rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) L (fun k hk => by
      rw [HeatUpper.cg_below j k n (Nat.lt_of_lt_of_le hk h)]; unfold cN; lib_ring), SecondRingShift.sumN_zero]
    exact O.mul_nonneg _ _ f0 (sumN_nn K O _ (fun k => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (hHn k)) L)

/-- C_n(L) ≤ (1+3Q⁶) Σ_{j,k<L} δ(k,|n−j|) H_j H_k -/
theorem C_upper2 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one) (L n : Nat) :
    O.le (C K (hH K Q) L n) (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6)))
      (sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (K.mul (hH K Q j) (hH K Q k))) L) L)) := by
  have hHn := hH_nn K O h1 Q hQ0
  unfold C
  rw [← sumN_mul]
  apply SecondRingC1.sumN_mono K O; intro j
  rw [SecondRing.sumN_ext_lt K _ (fun k => K.mul (hH K Q j) (K.mul (cN K (Fusion.cg j k n)) (hH K Q k))) L
    (fun k _ => by lib_ring), sumN_mul,
    SecondRing.sumN_ext_lt K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (K.mul (hH K Q j) (hH K Q k)))
      (fun k => K.mul (hH K Q j) (K.mul (cN K (SU2Haar.dl k (dist j n))) (hH K Q k))) L (fun k _ => by lib_ring), sumN_mul]
  have := O.mul_le_mul_right _ _ (hH K Q j) (inner2 K O h1 Q hQ0 hQ1 h6 j n L) (hHn j)
  rw [K.mul_comm (sumN K _ L) (hH K Q j)] at this
  rw [show K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (K.mul (hH K Q j)
      (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (hH K Q k)) L))
    = K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (hH K Q k)) L)) (hH K Q j) by lib_ring]
  exact this

/-- the tail indicator: D(j, k'+1) = δ(k'+1+n, j), D(j,0) = 0 -/
def D (n : Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => SU2Haar.dl (k + 1 + n) j

theorem dist_self' : ∀ j, dist j j = 0
  | 0 => rfl
  | j + 1 => dist_self' j

/-- δ(k, |n−j|) ≤ δ(j+k, n) + D(j,k) -/
theorem dl_split (j k n : Nat) : SU2Haar.dl k (dist j n) ≤ SU2Haar.dl (j + k) n + D n j k := by
  cases Nat.decEq k (dist j n) with
  | isFalse h => rw [Fusion.dl_ne k (dist j n) h]; exact Nat.zero_le _
  | isTrue h =>
    have e1 : SU2Haar.dl k (dist j n) = 1 := by rw [h]; exact SU2Char.dl_self _
    rw [e1]
    cases HeatUpper.dist_cases j n with
    | inl e =>
      rw [show j + k = n by rw [h]; exact e, SU2Char.dl_self]; exact Nat.le_add_right 1 _
    | inr e =>
      cases k with
      | zero =>
        rw [show j + 0 = n by rw [← e, ← h]; rfl, SU2Char.dl_self]; exact Nat.le_add_right 1 _
      | succ k =>
        show 1 ≤ SU2Haar.dl (j + (k + 1)) n + SU2Haar.dl (k + 1 + n) j
        rw [show k + 1 + n = j by rw [h, Nat.add_comm]; exact e, SU2Char.dl_self]
        exact Nat.le_add_left 1 _

section pair
variable (Q q : R)

def f6 : R := K.add K.one (K.mul (cN K 3) (pwR K Q 6))
def Lam (n : Nat) : R := K.mul (cN K (n + 2)) (K.mul (pwR K q (3 + n * 2)) (f6 K Q))
def g (n : Nat) (j k : Nat) : R := K.mul (cN K (SU2Haar.dl (j + k) n)) (K.mul (hH K Q j) (hH K Q k))


/-- heat_m re-indexed by n: 4 Λ(n) H_m ≤ k (n+1) H_{m+1} times any nonnegative factor -/
theorem hm (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (hq0 : O.le K.zero q)
    (hq3 : O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)))
    (hq2 : O.le (K.mul (cN K 5) (K.mul q q)) (K.mul (cN K 8) (pwR K Q 4))) (m t k n : Nat) (hn : 2 * m + t = n)
    (hN : 64 * 3 ^ 0 * 9 ^ (2 * m + t + t) * (8 ^ (2 * m + t) * ((2 * m + t + 2) * (m + 1)))
      ≤ k * (7 * 5 ^ 0 * 25 ^ (2 * m + t + t)) * (5 ^ (2 * m + t) * ((2 * m + t + 1) * (m + 2))))
    (z : R) (hz : O.le K.zero z) :
    O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q m) z)))
      (K.mul (cN K k) (K.mul (cN K (n + 1)) (K.mul (hH K Q (m + 1)) z))) := by
  have t := O.mul_le_mul_right _ _ z (HeatClose.heat_m K O h1 h10 Q q hQ0 h5 hq0 hq3 hq2 m t k hN) hz
  rw [hn] at t
  unfold Lam f6
  rw [show K.mul (K.mul (cN K 4) (K.mul (cN K (n + 2)) (K.mul (pwR K q (3 + n * 2))
        (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (hH K Q m))))) z
      = K.mul (cN K 4) (K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K q (3 + n * 2)) (K.add K.one (K.mul (cN K 3) (pwR K Q 6)))))
          (K.mul (hH K Q m) z)) by lib_ring,
    show K.mul (K.mul (cN K k) (K.mul (cN K (n + 1)) (hH K Q (m + 1)))) z
      = K.mul (cN K k) (K.mul (cN K (n + 1)) (K.mul (hH K Q (m + 1)) z)) by lib_ring] at t
  exact t
theorem ex_add (a b : Nat) (h : a ≤ b) : ∃ s, b = a + s := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨s, hs⟩ := ih; exact ⟨s + 1, by rw [hs]; rfl⟩

theorem g_eq (n j k : Nat) (h : j + k = n) : g K Q n j k = K.mul (hH K Q j) (hH K Q k) := by
  unfold g; rw [h, SU2Char.dl_self]; unfold cN; lib_ring

theorem g_ne (n j k : Nat) (h : j + k ≠ n) : g K Q n j k = K.zero := by
  unfold g; rw [Fusion.dl_ne _ _ h]; unfold cN; lib_ring

/-- **pair inequality** for the target (a+1, b) -/
theorem pair (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (hq0 : O.le K.zero q)
    (hq3 : O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)))
    (hq2 : O.le (K.mul (cN K 5) (K.mul q q)) (K.mul (cN K 8) (pwR K Q 4))) (n : Nat) (hn1 : 1 ≤ n) (a b : Nat) :
    O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (HeatMatch.A K (g K Q n) (a + 1) b) (HeatMatch.B K (g K Q n) (a + 1) b))))
      (K.mul (cN K 4) (K.mul (cN K (n + 1)) (g K Q (n + 1) (a + 1) b))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have gnn : ∀ m j k, O.le K.zero (g K Q m j k) := fun m j k =>
    O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (hHn j) (hHn k))
  have hm' := hm K O Q q h1 h10 hQ0 h5 hq0 hq3 hq2
  have rhs0 : O.le K.zero (K.mul (cN K 4) (K.mul (cN K (n + 1)) (g K Q (n + 1) (a + 1) b))) :=
    O.mul_nonneg _ _ (nn 4) (O.mul_nonneg _ _ (nn _) (gnn _ _ _))
  have lhs0 : ∀ x y : R, x = K.zero → y = K.zero →
      K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add x y)) = K.zero := by
    intro x y hx hy; rw [hx, hy]; lib_ring
  have eA : HeatMatch.A K (g K Q n) (a + 1) b = if a ≤ b then g K Q n a b else K.zero := rfl
  cases Nat.decEq (a + b) n with
  | isFalse hne =>
    rw [lhs0 _ _ (by
        rw [eA]; cases Nat.decLe a b with
        | isTrue h => rw [if_pos h, g_ne K Q n a b hne]
        | isFalse h => rw [if_neg h]) (by
        cases b with
        | zero => rfl
        | succ b =>
          show (if b < a + 1 then g K Q n (a + 1) b else K.zero) = K.zero
          cases Nat.decLt b (a + 1) with
          | isTrue h => rw [if_pos h, g_ne K Q n (a + 1) b (by rw [show a + 1 + b = a + (b + 1) by lib_nat]; exact hne)]
          | isFalse h => rw [if_neg h])]
    exact rhs0
  | isTrue he =>
    rw [g_eq K Q (n + 1) (a + 1) b (by rw [← he]; lib_nat)]
    have rhs1 : O.le K.zero (K.mul (cN K 4) (K.mul (cN K (n + 1)) (K.mul (hH K Q (a + 1)) (hH K Q b)))) :=
      O.mul_nonneg _ _ (nn 4) (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (hHn _) (hHn _)))
    -- k(n+1)H H ≤ 4(n+1)H H for k ≤ 4
    have up : ∀ (k : Nat), k ≤ 4 → ∀ z : R, O.le K.zero z → O.le (K.mul (cN K k) z) (K.mul (cN K 4) z) :=
      fun k hk z hz => O.mul_le_mul_right _ _ z (SU2CharExp.cN_mono K O h1 k 4 hk) hz
    cases Nat.lt_or_ge b a with
    | inl hba =>
      -- (iv): A = 0; b = b'+1 with b' + 2 ≤ a + 1
      rw [eA, if_neg (Nat.not_le_of_gt hba)]
      cases b with
      | zero =>
        rw [lhs0 K.zero (HeatMatch.B K (g K Q n) (a + 1) 0) rfl rfl]; exact rhs1
      | succ b' =>
        show O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add K.zero
            (if b' < a + 1 then g K Q n (a + 1) b' else K.zero)))) _
        rw [if_pos (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hba)), g_eq K Q n (a + 1) b' (by rw [← he]; lib_nat)]
        obtain ⟨s, rfl⟩ := ex_add (b' + 2) a hba
        have t := hm' b' (s + 1 + 2) 1 n (by rw [← he]; lib_nat) (HeatNat.fam2 (s + 1) b') (hH K Q (b' + 2 + s + 1)) (hHn _)
        have t2 := O.le_trans _ _ _ t (up 1 (by decide) _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (hHn _) (hHn _))))
        rw [show K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add K.zero (K.mul (hH K Q (b' + 2 + s + 1)) (hH K Q b'))))
            = K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q b') (hH K Q (b' + 2 + s + 1)))) by lib_ring,
          show K.mul (cN K 4) (K.mul (cN K (n + 1)) (K.mul (hH K Q (b' + 2 + s + 1)) (hH K Q (b' + 1))))
            = K.mul (cN K 4) (K.mul (cN K (n + 1)) (K.mul (hH K Q (b' + 1)) (hH K Q (b' + 2 + s + 1)))) by lib_ring]
        exact t2
    | inr hab =>
      rw [eA, if_pos hab, g_eq K Q n a b he]
      obtain ⟨s, rfl⟩ := ex_add a b hab
      cases s with
      | zero =>
        cases a with
        | zero => exact absurd (show 1 ≤ 0 by rw [← he] at hn1; exact hn1) (by decide)
        | succ c =>
          show O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (K.mul (hH K Q (c + 1)) (hH K Q (c + 1)))
              (if c < c + 1 + 1 then g K Q n (c + 1 + 1) c else K.zero)))) _
          rw [if_pos (Nat.lt_succ_of_lt (Nat.lt_succ_self c)), g_eq K Q n (c + 1 + 1) c (by rw [← he]; lib_nat)]
          have t1 := hm' (c + 1) 0 3 n (by rw [← he]; lib_nat) (HeatNat.fam0 c) (hH K Q (c + 1)) (hHn _)
          have t2 := hm' c (0 + 2) 1 n (by rw [← he]; lib_nat) (HeatNat.fam2 0 c) (hH K Q (c + 1 + 1)) (hHn _)
          have t := O.add_le_add _ _ _ _ t1 t2
          rw [show K.add (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q (c + 1)) (hH K Q (c + 1)))))
                (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q c) (hH K Q (c + 1 + 1)))))
              = K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (K.mul (hH K Q (c + 1)) (hH K Q (c + 1)))
                  (K.mul (hH K Q (c + 1 + 1)) (hH K Q c)))) by lib_ring,
            show K.add (K.mul (cN K 3) (K.mul (cN K (n + 1)) (K.mul (hH K Q (c + 1 + 1)) (hH K Q (c + 1)))))
                (K.mul (cN K 1) (K.mul (cN K (n + 1)) (K.mul (hH K Q (c + 1)) (hH K Q (c + 1 + 1)))))
              = K.mul (cN K 4) (K.mul (cN K (n + 1)) (K.mul (hH K Q (c + 1 + 1)) (hH K Q (c + 1)))) by
                unfold cN; lib_ring] at t
          exact t
      | succ s =>
        cases s with
        | zero =>
          show O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (K.mul (hH K Q a) (hH K Q (a + 1)))
              (if a < a + 1 then g K Q n (a + 1) a else K.zero)))) _
          rw [if_pos (Nat.lt_succ_self a), g_eq K Q n (a + 1) a (by rw [← he]; lib_nat)]
          have t1 := hm' a 1 2 n (by rw [← he]; lib_nat) (HeatNat.fam1 a) (hH K Q (a + 1)) (hHn _)
          have t := O.add_le_add _ _ _ _ t1 t1
          rw [show K.add (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q a) (hH K Q (a + 1)))))
                (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q a) (hH K Q (a + 1)))))
              = K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (K.mul (hH K Q a) (hH K Q (a + 1)))
                  (K.mul (hH K Q (a + 1)) (hH K Q a)))) by lib_ring,
            show K.add (K.mul (cN K 2) (K.mul (cN K (n + 1)) (K.mul (hH K Q (a + 1)) (hH K Q (a + 1)))))
                (K.mul (cN K 2) (K.mul (cN K (n + 1)) (K.mul (hH K Q (a + 1)) (hH K Q (a + 1)))))
              = K.mul (cN K 4) (K.mul (cN K (n + 1)) (K.mul (hH K Q (a + 1)) (hH K Q (a + 1)))) by
                unfold cN; lib_ring] at t
          exact t
        | succ s' =>
          show O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (K.mul (hH K Q a) (hH K Q (a + (s' + 1 + 1))))
              (if a + s' + 1 < a + 1 then g K Q n (a + 1) (a + s' + 1) else K.zero)))) _
          rw [if_neg (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.le_add_right a s')))]
          have t1 := hm' a (s' + 2) 1 n (by rw [← he]; lib_nat) (HeatNat.fam2 s' a) (hH K Q (a + (s' + 1 + 1))) (hHn _)
          have t2 := O.le_trans _ _ _ t1 (up 1 (by decide) _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (hHn _) (hHn _))))
          rw [show K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (K.mul (hH K Q a) (hH K Q (a + (s' + 1 + 1)))) K.zero))
            = K.mul (cN K 4) (K.mul (Lam K Q q n) (K.mul (hH K Q a) (hH K Q (a + (s' + 1 + 1))))) by lib_ring]
          exact t2

/-- corner: A(L, k) = 0 for k < L when n + 2 < 2L -/
theorem corner (n L : Nat) (hL : n + 2 < L + L) (k : Nat) (hk : k < L) :
    HeatMatch.A K (g K Q n) L k = K.zero := by
  cases L with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ L =>
    show (if L ≤ k then g K Q n L k else K.zero) = K.zero
    cases Nat.decLe L k with
    | isFalse h => rw [if_neg h]
    | isTrue h =>
      rw [if_pos h]
      have e : k = L := Nat.le_antisymm (Nat.le_of_lt_succ hk) h
      subst e
      exact g_ne K Q n k k (fun hh => by
        rw [← hh] at hL
        exact absurd hL (by rw [show k + k + 2 = k + 1 + (k + 1) by lib_nat]; exact Nat.lt_irrefl _))

/-- H is nonincreasing (0 ≤ Q ≤ 1, 2Q⁶ ≤ 1) -/
theorem hH_dec (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h2 : O.le (K.mul (cN K 2) (pwR K Q 6)) K.one) : ∀ i d, O.le (hH K Q (i + d)) (hH K Q i)
  | _, 0 => O.le_refl _
  | i, d + 1 => by
    have r := HeatLower.hH_ratio6 K O h1 Q hQ0 hQ1 (i + d)
    have s := O.mul_le_mul_right _ _ (hH K Q (i + d)) h2 (hH_nn K O h1 Q hQ0 _)
    rw [K.one_mul] at s
    exact O.le_trans _ _ _ r (O.le_trans _ _ _ s (hH_dec h1 hQ0 hQ1 h2 i d))

def TT (n L : Nat) : R := sumN K (fun j => sumN K (fun k => K.mul (cN K (D n j k)) (K.mul (hH K Q j) (hH K Q k))) L) L
def R0 (n L : Nat) : R := sumN K (fun b => g K Q (n + 1) 0 b) L

theorem hH0 : hH K Q 0 = K.one := by unfold hH; show K.mul (cN K 1) K.one = K.one; unfold cN; lib_ring

theorem R0_eq (n L : Nat) : R0 K Q n L = sumN K (fun b => K.mul (cN K (SU2Haar.dl b (n + 1))) (hH K Q b)) L := by
  unfold R0 g
  apply SecondRing.sumN_ext_lt K _ _ L; intro b _
  rw [Nat.zero_add, hH0]; lib_ring

/-- one column of the tail: Σ_j D(j,k) H_j H_k ≤ H_k · R0 -/
theorem tt_col (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h2 : O.le (K.mul (cN K 2) (pwR K Q 6)) K.one) (n L k : Nat) :
    O.le (sumN K (fun j => K.mul (cN K (D n j k)) (K.mul (hH K Q j) (hH K Q k))) L) (K.mul (hH K Q k) (R0 K Q n L)) := by
  have hHn := hH_nn K O h1 Q hQ0
  have R0n : O.le K.zero (R0 K Q n L) := by
    rw [R0_eq]; exact sumN_nn K O _ (fun b => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (hHn b)) L
  cases k with
  | zero =>
    rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) L (fun j _ => by show K.mul (cN K 0) _ = _; unfold cN; lib_ring),
      SecondRingShift.sumN_zero]
    exact O.mul_nonneg _ _ (hHn 0) R0n
  | succ k =>
    rw [SecondRing.sumN_ext_lt K _ (fun j => K.mul (hH K Q (k + 1)) (K.mul (cN K (SU2Haar.dl j (k + 1 + n))) (hH K Q j))) L
      (fun j _ => by show K.mul (cN K (SU2Haar.dl (k + 1 + n) j)) _ = _; rw [SU2Haar.dl_symm]; lib_ring), sumN_mul]
    have inner : O.le (sumN K (fun j => K.mul (cN K (SU2Haar.dl j (k + 1 + n))) (hH K Q j)) L) (R0 K Q n L) := by
      cases Nat.lt_or_ge (k + 1 + n) L with
      | inl h =>
        rw [dsum_eq K (hH K Q) _ L h, R0_eq, dsum_eq K (hH K Q) (n + 1) L
          (Nat.lt_of_le_of_lt (by rw [show k + 1 + n = n + 1 + k by lib_nat]; exact Nat.le_add_right _ _) h),
          show k + 1 + n = n + 1 + k by lib_nat]
        exact hH_dec K O Q h1 hQ0 hQ1 h2 (n + 1) k
      | inr h => rw [dsum_zero K (hH K Q) _ L h]; exact R0n
    have := O.mul_le_mul_right _ _ (hH K Q (k + 1)) inner (hHn _)
    rw [K.mul_comm _ (hH K Q (k + 1)), K.mul_comm (R0 K Q n L)] at this
    exact this

theorem Lam_nn (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hq0 : O.le K.zero q) (n : Nat) : O.le K.zero (Lam K Q q n) := by
  unfold Lam f6
  refine O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (AreaLower.pw_nn K O q hq0 h1 _) ?_)
  have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (AreaLower.pw_nn K O Q hQ0 h1 6))
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

/-- **tail**: 4 Λ(n) TT ≤ 4 (n+1) R0 (n ≥ 1) -/
theorem tt_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (hq0 : O.le K.zero q)
    (hq3 : O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)))
    (hq2 : O.le (K.mul (cN K 5) (K.mul q q)) (K.mul (cN K 8) (pwR K Q 4)))
    (h2 : O.le (K.mul (cN K 2) (pwR K Q 6)) K.one) (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one)
    (n : Nat) (hn1 : 1 ≤ n) (L : Nat) :
    O.le (K.mul (cN K 4) (K.mul (Lam K Q q n) (TT K Q n L))) (K.mul (cN K 4) (K.mul (cN K (n + 1)) (R0 K Q n L))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have R0n : O.le K.zero (R0 K Q n L) := by
    rw [R0_eq]; exact sumN_nn K O _ (fun b => O.mul_nonneg _ _ (nn _) (hHn b)) L
  -- TT ≤ (Σ_k sh H₊ k) R0 ≤ (1+3Q¹⁰) H₁ R0
  have col : ∀ k, O.le (sumN K (fun j => K.mul (cN K (D n j k)) (K.mul (hH K Q j) (hH K Q k))) L)
      (K.mul (SecondRingShift.sh K (fun k' => hH K Q (k' + 1)) k) (R0 K Q n L)) := by
    intro k
    cases k with
    | zero =>
      rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) L (fun j _ => by show K.mul (cN K 0) _ = _; unfold cN; lib_ring),
        SecondRingShift.sumN_zero]
      show O.le K.zero (K.mul K.zero (R0 K Q n L)); rw [show K.mul K.zero (R0 K Q n L) = K.zero by lib_ring]
      exact O.le_refl _
    | succ k => exact tt_col K O Q h1 hQ0 hQ1 h2 n L (k + 1)
  have t1 : O.le (TT K Q n L) (K.mul (sumN K (SecondRingShift.sh K (fun k' => hH K Q (k' + 1))) L) (R0 K Q n L)) := by
    unfold TT
    rw [AbelLR.sum_swap K (fun j k => K.mul (cN K (D n j k)) (K.mul (hH K Q j) (hH K Q k))) L L,
      K.mul_comm, ← sumN_mul]
    apply sumN_mono K O; intro k
    rw [K.mul_comm (R0 K Q n L)]; exact col k
  have t2 := SecondRingShift.sh_sum_le K O (fun k' => hH K Q (k' + 1)) (fun k' => hHn _) L
  have t3 := HeatTail.tail K O h1 Q hQ0 hQ1 h6 L 1
  rw [HeatUpper.tl_eq] at t3
  rw [SecondRing.sumN_ext_lt K (fun i => hH K Q (1 + i)) (fun k' => hH K Q (k' + 1)) L (fun i _ => by rw [Nat.add_comm])] at t3
  have tb : O.le (TT K Q n L) (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (hH K Q 1)) (R0 K Q n L)) :=
    O.le_trans _ _ _ t1 (O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ t2 t3) R0n)
  -- 4Λ ≤ 2(n+1) H₁
  have l4 : O.le (K.mul (cN K 4) (Lam K Q q n)) (K.mul (cN K 2) (K.mul (cN K (n + 1)) (hH K Q 1))) := by
    obtain ⟨n', rfl⟩ := ex_add 1 n hn1
    cases n' with
    | zero =>
      have t := hm K O Q q h1 h10 hQ0 h5 hq0 hq3 hq2 0 1 2 (1 + 0) rfl (HeatNat.fam1 0) K.one h1
      rw [hH0] at t
      rw [show K.mul (cN K 4) (Lam K Q q (1 + 0)) = K.mul (cN K 4) (K.mul (Lam K Q q (1 + 0)) (K.mul K.one K.one)) by lib_ring,
        show K.mul (cN K 2) (K.mul (cN K (1 + 0 + 1)) (hH K Q 1)) = K.mul (cN K 2) (K.mul (cN K (1 + 0 + 1)) (K.mul (hH K Q (0 + 1)) K.one)) by
          rw [show (0 + 1 : Nat) = 1 from rfl]; lib_ring]
      exact t
    | succ t' =>
      have t := hm K O Q q h1 h10 hQ0 h5 hq0 hq3 hq2 0 (t' + 2) 1 (1 + (t' + 1)) (by lib_nat) (HeatNat.fam2 t' 0) K.one h1
      rw [hH0] at t
      refine O.le_trans _ _ _ (by
        rw [show K.mul (cN K 4) (Lam K Q q (1 + (t' + 1))) = K.mul (cN K 4) (K.mul (Lam K Q q (1 + (t' + 1))) (K.mul K.one K.one)) by lib_ring]
        exact t) ?_
      have := O.mul_le_mul_right _ _ (K.mul (cN K (1 + (t' + 1) + 1)) (K.mul (hH K Q (0 + 1)) K.one))
        (SU2CharExp.cN_mono K O h1 1 2 (by decide)) (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (hHn _) h1))
      rw [show K.mul (cN K 2) (K.mul (cN K (1 + (t' + 1) + 1)) (K.mul (hH K Q (0 + 1)) K.one))
        = K.mul (cN K 2) (K.mul (cN K (1 + (t' + 1) + 1)) (hH K Q 1)) by rw [show (0 + 1 : Nat) = 1 from rfl]; lib_ring] at this
      exact this
  have H1e : hH K Q 1 = K.mul (cN K 2) (pwR K Q 6) := rfl
  have H1le : O.le (hH K Q 1) K.one := by rw [H1e]; exact h2
  have f10le : O.le (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (cN K 2) := by
    have a := O.mul_le_mul_right _ _ (pwR K Q 10) (SU2CharExp.cN_mono K O h1 3 6 (by decide)) (AreaLower.pw_nn K O Q hQ0 h1 10)
    have b := O.add_le_add _ _ _ _ (O.le_refl K.one) (O.le_trans _ _ _ a h6)
    rw [show K.add K.one K.one = cN K 2 by unfold cN; lib_ring] at b; exact b
  have f10n : O.le K.zero (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (nn 3) (AreaLower.pw_nn K O Q hQ0 h1 10))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  -- f10 H₁ H₁ ≤ 2
  have hh : O.le (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (K.mul (hH K Q 1) (hH K Q 1))) (cN K 2) := by
    have a := SecondRingAlg.sq_mono K O _ _ (hHn 1) H1le
    rw [K.one_mul] at a
    have b := O.mul_le_mul_right _ _ (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) a f10n
    rw [K.one_mul, K.mul_comm] at b
    exact O.le_trans _ _ _ b f10le
  have Ln := Lam_nn K O Q q h1 hQ0 hq0 n
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K 4) (Lam K Q q n)) tb (O.mul_nonneg _ _ (nn 4) Ln)
  have s2 := O.mul_le_mul_right _ _ (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (hH K Q 1)) (R0 K Q n L)) l4
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ f10n (hHn 1)) R0n)
  have s3 := O.mul_le_mul_right _ _ (K.mul (cN K 2) (K.mul (cN K (n + 1)) (R0 K Q n L))) hh
    (O.mul_nonneg _ _ (nn 2) (O.mul_nonneg _ _ (nn _) R0n))
  rw [show K.mul (TT K Q n L) (K.mul (cN K 4) (Lam K Q q n)) = K.mul (cN K 4) (K.mul (Lam K Q q n) (TT K Q n L)) by lib_ring,
    show K.mul (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (hH K Q 1)) (R0 K Q n L)) (K.mul (cN K 4) (Lam K Q q n))
      = K.mul (K.mul (cN K 4) (Lam K Q q n)) (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (hH K Q 1)) (R0 K Q n L)) by lib_ring] at s1
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 ?_)
  rw [show K.mul (K.mul (cN K 2) (K.mul (cN K (n + 1)) (hH K Q 1))) (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (hH K Q 1)) (R0 K Q n L))
      = K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (K.mul (hH K Q 1) (hH K Q 1))) (K.mul (cN K 2) (K.mul (cN K (n + 1)) (R0 K Q n L))) by lib_ring]
  rw [show K.mul (cN K 2) (K.mul (cN K 2) (K.mul (cN K (n + 1)) (R0 K Q n L))) = K.mul (cN K 4) (K.mul (cN K (n + 1)) (R0 K Q n L)) by
    unfold cN; lib_ring] at s3
  exact s3

/-- **G44a (small Q)**: (n+2) q^{2n+3} C_n(L) ≤ (n+1) C_{n+1}(L) for 1 ≤ n, n + 2 < 2L, 0 ≤ Q ≤ 3/5,
    0 ≤ q, q³ ≤ 2Q⁶, 5q² ≤ 8Q⁴ — the ratios c_n / ((n+1) q^{n(n+2)}) increase. -/
theorem heat_monotone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (hq0 : O.le K.zero q)
    (hq3 : O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)))
    (hq2 : O.le (K.mul (cN K 5) (K.mul q q)) (K.mul (cN K 8) (pwR K Q 4)))
    (n : Nat) (hn1 : 1 ≤ n) (L : Nat) (hL : n + 2 < L + L) :
    O.le (K.mul (cN K (n + 2)) (K.mul (pwR K q (3 + n * 2)) (C K (hH K Q) L n)))
      (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  obtain ⟨hQ1, c3, _⟩ := HeatStepQ6.conds K O h1 h10 Q hQ0 h5
  have q3n := AreaLower.pw_nn K O Q hQ0 h1 3
  have h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one := by
    have sq := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 4) q3n) c3
    rw [show K.mul (K.mul (cN K 4) (pwR K Q 3)) (K.mul (cN K 4) (pwR K Q 3)) = K.mul (cN K 16) (K.mul (pwR K Q 3) (pwR K Q 3)) by
      unfold cN; lib_ring, ← GKS.pwR_add, K.one_mul] at sq
    exact sq
  have q6n := AreaLower.pw_nn K O Q hQ0 h1 6
  have up6 : ∀ c, c ≤ 16 → O.le (K.mul (cN K c) (pwR K Q 6)) K.one := fun c hc =>
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 c 16 hc) q6n) h16
  have h2 := up6 2 (by decide)
  have h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one := by
    have a := O.mul_le_mul_right _ _ (cN K 6) (SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 4) (nn 6)
    rw [K.mul_comm, K.mul_comm (pwR K Q 6)] at a
    exact O.le_trans _ _ _ a (up6 6 (by decide))
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := by
    cases L with
    | zero => exact absurd hL (Nat.not_lt_zero _)
    | succ L' => exact ⟨L', rfl⟩
  -- (1) C_n ≤ f6 U'
  have u1 := C_upper2 K O h1 Q hQ0 hQ1 h6 (L' + 1) n
  -- (2) U' ≤ S_n + TT
  have u2 : O.le (sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (K.mul (hH K Q j) (hH K Q k))) (L' + 1)) (L' + 1))
      (K.add (sumN K (fun j => sumN K (fun k => g K Q n j k) (L' + 1)) (L' + 1)) (TT K Q n (L' + 1))) := by
    unfold TT
    rw [← sumN_add]
    apply sumN_mono K O; intro j
    rw [← sumN_add]
    apply sumN_mono K O; intro k
    have := O.mul_le_mul_right _ _ (K.mul (hH K Q j) (hH K Q k)) (SU2CharExp.cN_mono K O h1 _ _ (dl_split j k n))
      (O.mul_nonneg _ _ (hHn j) (hHn k))
    rw [cN_add] at this
    unfold g
    rw [show K.mul (K.add (cN K (SU2Haar.dl (j + k) n)) (cN K (D n j k))) (K.mul (hH K Q j) (hH K Q k))
      = K.add (K.mul (cN K (SU2Haar.dl (j + k) n)) (K.mul (hH K Q j) (hH K Q k))) (K.mul (cN K (D n j k)) (K.mul (hH K Q j) (hH K Q k))) by lib_ring] at this
    exact this
  -- (3) matching
  have u3 := HeatMatch.match_eq K (g K Q n) (L' + 1) (corner K Q n (L' + 1) hL)
  -- (4) rows
  have rows : O.le (K.mul (cN K 4) (K.mul (Lam K Q q n)
        (sumN K (fun a => sumN K (fun b => K.add (HeatMatch.A K (g K Q n) a b) (HeatMatch.B K (g K Q n) a b)) (L' + 1)) (L' + 1))))
      (K.mul (cN K 4) (K.mul (cN K (n + 1)) (sumN K (fun a => sumN K (fun b => g K Q (n + 1) (a + 1) b) (L' + 1)) L'))) := by
    rw [sumN_shift]
    have r0 : sumN K (fun b => K.add (HeatMatch.A K (g K Q n) 0 b) (HeatMatch.B K (g K Q n) 0 b)) (L' + 1) = K.zero := by
      rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) (L' + 1) (fun b _ => by
        cases b with
        | zero => show K.add K.zero K.zero = K.zero; lib_ring
        | succ b =>
          show K.add K.zero (if b < 0 then g K Q n 0 b else K.zero) = K.zero
          rw [if_neg (Nat.not_lt_zero b)]; lib_ring), SecondRingShift.sumN_zero]
    rw [r0, show K.add K.zero (sumN K (fun k => sumN K (fun b => K.add (HeatMatch.A K (g K Q n) (k + 1) b) (HeatMatch.B K (g K Q n) (k + 1) b)) (L' + 1)) L')
      = sumN K (fun k => sumN K (fun b => K.add (HeatMatch.A K (g K Q n) (k + 1) b) (HeatMatch.B K (g K Q n) (k + 1) b)) (L' + 1)) L' by lib_ring]
    rw [← sumN_mul, ← sumN_mul, ← sumN_mul, ← sumN_mul]
    apply sumN_mono K O; intro a
    rw [← sumN_mul, ← sumN_mul, ← sumN_mul, ← sumN_mul]
    apply sumN_mono K O; intro b
    have := pair K O Q q h1 h10 hQ0 h5 hq0 hq3 hq2 n hn1 a b
    rw [show K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (HeatMatch.A K (g K Q n) (a + 1) b) (HeatMatch.B K (g K Q n) (a + 1) b)))
      = K.mul (cN K 4) (K.mul (Lam K Q q n) (K.add (HeatMatch.A K (g K Q n) (a + 1) b) (HeatMatch.B K (g K Q n) (a + 1) b))) from rfl] at this
    exact this
  -- (5) tail and (6) lower bound
  have tt := tt_bound K O Q q h1 h10 hQ0 hQ1 h5 hq0 hq3 hq2 h2 h6 n hn1 (L' + 1)
  have sc := HeatUpper.S_le_C K O h1 (hH K Q) hHn (L' + 1) (n + 1)
  have sEq : HeatUpper.S K (hH K Q) (L' + 1) (n + 1) = K.add (R0 K Q n (L' + 1))
      (sumN K (fun a => sumN K (fun b => g K Q (n + 1) (a + 1) b) (L' + 1)) L') := by
    show sumN K (fun j => sumN K (fun k => g K Q (n + 1) j k) (L' + 1)) (L' + 1) = _
    rw [sumN_shift]; rfl
  rw [u3] at u2
  generalize sumN K (fun a => sumN K (fun b => K.add (HeatMatch.A K (g K Q n) a b) (HeatMatch.B K (g K Q n) a b)) (L' + 1)) (L' + 1) = SA at u2 rows
  generalize sumN K (fun a => sumN K (fun b => g K Q (n + 1) (a + 1) b) (L' + 1)) L' = SR at rows sEq
  generalize TT K Q n (L' + 1) = T at u2 tt
  generalize R0 K Q n (L' + 1) = r at tt sEq
  rw [sEq] at sc
  have Ln := Lam_nn K O Q q h1 hQ0 hq0 n
  -- 4ΛU' ≤ 4Λ(SA + T) ≤ 4(n+1)(r + SR)
  have v1 := O.mul_le_mul_right _ _ (K.mul (cN K 4) (Lam K Q q n)) u2 (O.mul_nonneg _ _ (nn 4) Ln)
  have v2 := O.add_le_add _ _ _ _ rows tt
  have v3 := O.le_trans _ _ _ v1 (by
    rw [show K.mul (K.add SA T) (K.mul (cN K 4) (Lam K Q q n))
      = K.add (K.mul (cN K 4) (K.mul (Lam K Q q n) SA)) (K.mul (cN K 4) (K.mul (Lam K Q q n) T)) by lib_ring]
    exact v2)
  have v4 := O.le_trans _ _ _ v3 (by
    rw [show K.add (K.mul (cN K 4) (K.mul (cN K (n + 1)) SR)) (K.mul (cN K 4) (K.mul (cN K (n + 1)) r))
      = K.mul (K.mul (cN K 4) (cN K (n + 1))) (K.add r SR) by lib_ring]
    exact O.mul_le_mul_right _ _ _ sc (O.mul_nonneg _ _ (nn 4) (nn _)) |> fun h => by
      rw [K.mul_comm (K.add r SR), K.mul_comm (C K (hH K Q) (L' + 1) (n + 1))] at h; exact h)
  -- C_n side
  have w := O.mul_le_mul_right _ _ (K.mul (cN K 4) (K.mul (cN K (n + 2)) (pwR K q (3 + n * 2)))) u1
    (O.mul_nonneg _ _ (nn 4) (O.mul_nonneg _ _ (nn _) (AreaLower.pw_nn K O q hq0 h1 _)))
  have w2 := O.le_trans _ _ _ w (by
    unfold Lam f6 at v4
    rw [show K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (K.mul (hH K Q j) (hH K Q k))) (L' + 1)) (L' + 1)))
          (K.mul (cN K 4) (K.mul (cN K (n + 2)) (pwR K q (3 + n * 2))))
        = K.mul (sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j n))) (K.mul (hH K Q j) (hH K Q k))) (L' + 1)) (L' + 1))
            (K.mul (cN K 4) (K.mul (cN K (n + 2)) (K.mul (pwR K q (3 + n * 2)) (K.add K.one (K.mul (cN K 3) (pwR K Q 6)))))) by lib_ring]
    exact v4)
  rw [show K.mul (C K (hH K Q) (L' + 1) n) (K.mul (cN K 4) (K.mul (cN K (n + 2)) (pwR K q (3 + n * 2))))
      = K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K q (3 + n * 2)) (C K (hH K Q) (L' + 1) n))) (cN K 4) by lib_ring,
    show K.mul (K.mul (cN K 4) (cN K (n + 1))) (C K (hH K Q) (L' + 1) (n + 1))
      = K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) (L' + 1) (n + 1))) (cN K 4) by lib_ring] at w2
  exact O.pos_cancel _ _ _ (nn 4) (GridQ.cN_pos K O h1 h10 3) w2

end pair

end HeatAssemble

#print axioms HeatAssemble.inner2
#print axioms HeatAssemble.C_upper2
#print axioms HeatAssemble.dist_self'
#print axioms HeatAssemble.dl_split
#print axioms HeatAssemble.hm
#print axioms HeatAssemble.ex_add
#print axioms HeatAssemble.pair
#print axioms HeatAssemble.corner
#print axioms HeatAssemble.hH_dec
#print axioms HeatAssemble.hH0
#print axioms HeatAssemble.R0_eq
#print axioms HeatAssemble.tt_col
#print axioms HeatAssemble.Lam_nn
#print axioms HeatAssemble.tt_bound
#print axioms HeatAssemble.heat_monotone
