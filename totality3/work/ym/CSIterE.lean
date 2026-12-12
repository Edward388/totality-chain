/-
  ym/CSIterE — T45C-g5 step c14 (g5-5): iterated Cauchy–Schwarz with an error, over any ordered ring.  If
  0 ≤ c₀, c₁, |c_n| ≤ B and each doubling step holds up to E ≥ 0,
      c(m_j)² ≤ c₀ c(2 m_j) + E        (m_j = 2ʲ, j < Kt),
  then for k ≤ Kt
      c₁^{2ᵏ} ≤ c₀^{2ᵏ−1} c(2ᵏ) + D_k,
  with D₀ = 0, D_{k+1} = B^{2(2ᵏ−1)} E + 2 B^{2ᵏ} D_k + D_k², and D_k ≤ K_k E for 0 ≤ E ≤ 1 (K_k depends only on B
  and k), so the error disappears when E → 0 at a fixed number of doubling steps.
    De, De_nn         the error recursion
    cs_iterE          the statement above
    Kc, Kc_nn, De_le  D_k ≤ K_k E for 0 ≤ E ≤ 1
  Lean 4 core only, no axioms.
-/
import ym.CSGap
import ym.GapWilsonLim

namespace CSIterE

open YMChain LinkIntegral CSGap

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nn_add (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) := by
  have s := O.add_le_add _ _ _ _ hx hy
  rw [DetChain.add_zero'] at s
  exact s

/-- the error after k doubling steps -/
def De (B E : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (K.add (K.mul (pwR K B (ee k + ee k)) E)
      (K.mul (K.add (pwR K B (ee k + 1)) (pwR K B (ee k + 1))) (De B E k))) (K.mul (De B E k) (De B E k))

theorem De_nn (h1 : O.le K.zero K.one) (B E : R) (hB : O.le K.zero B) (hE : O.le K.zero E) : ∀ k, O.le K.zero (De K B E k)
  | 0 => O.le_refl _
  | k + 1 => by
    have d := De_nn h1 B E hB hE k
    have p1 := AreaLower.pw_nn K O B hB h1 (ee k + ee k)
    have p2 := AreaLower.pw_nn K O B hB h1 (ee k + 1)
    have a := O.mul_nonneg _ _ p1 hE
    have b := O.mul_nonneg _ _ (nn_add K O _ _ p2 p2) d
    have c := O.mul_nonneg _ _ d d
    exact nn_add K O _ _ (nn_add K O _ _ a b) c

/-- **iterated Cauchy–Schwarz with an error** -/
theorem cs_iterE (h1 : O.le K.zero K.one) (c : Nat → R) (B E : R) (hq : O.le K.zero (c 0)) (hl : O.le K.zero (c 1))
    (hB : ∀ n, O.le (c n) B) (hB0 : O.le K.zero B) (hE : O.le K.zero E) (Kt : Nat)
    (hcs : ∀ j, j < Kt → O.le (K.mul (c (ee j + 1)) (c (ee j + 1)))
      (K.add (K.mul (c 0) (c ((ee j + 1) + (ee j + 1)))) E)) :
    ∀ k, k ≤ Kt → O.le (pwR K (c 1) (ee k + 1)) (K.add (K.mul (pwR K (c 0) (ee k)) (c (ee k + 1))) (De K B E k))
  | 0, _ => by
    show O.le (pwR K (c 1) (0 + 1)) (K.add (K.mul (pwR K (c 0) 0) (c (0 + 1))) K.zero)
    have e : K.add (K.mul (pwR K (c 0) 0) (c (0 + 1))) K.zero = pwR K (c 1) (0 + 1) := by
      show K.add (K.mul K.one (c 1)) K.zero = K.mul K.one (c 1)
      lib_ring
    rw [e]; exact O.le_refl _
  | k + 1, hk => by
    have ih := cs_iterE h1 c B E hq hl hB hB0 hE Kt hcs k (Nat.le_of_lt hk)
    have hP : O.le K.zero (pwR K (c 1) (ee k + 1)) := AreaLower.pw_nn K O _ hl h1 _
    have s1 := sq_mono K O _ _ hP ih
    rw [ee_succ, GKS.pwR_add]
    refine O.le_trans _ _ _ s1 ?_
    -- names
    have hc0k : O.le K.zero (pwR K (c 0) (ee k)) := AreaLower.pw_nn K O _ hq h1 _
    have hQ : O.le K.zero (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) := O.mul_nonneg _ _ hc0k hc0k
    have s2 := O.mul_le_mul_right _ _ _ (hcs k hk) hQ
    have hD := De_nn K O h1 B E hB0 hE k
    -- c₀^{2ee k} ≤ B^{2ee k}
    have m1 : O.le (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) (pwR K B (ee k + ee k)) := by
      rw [GKS.pwR_add]
      have pm := GapWilsonLim.pw_mono' K O h1 (c 0) B hq (hB 0) (ee k)
      exact sq_mono K O _ _ hc0k pm
    -- A = c₀^{ee k} c(m) ≤ B^{ee k + 1}
    have m2 : O.le (K.mul (pwR K (c 0) (ee k)) (c (ee k + 1))) (pwR K B (ee k + 1)) := by
      have pm := GapWilsonLim.pw_mono' K O h1 (c 0) B hq (hB 0) (ee k)
      have a1 := O.mul_le_mul_right _ _ _ (hB (ee k + 1)) hc0k
      have a1' : O.le (K.mul (pwR K (c 0) (ee k)) (c (ee k + 1))) (K.mul (pwR K (c 0) (ee k)) B) := by
        rw [K.mul_comm (pwR K (c 0) (ee k)), K.mul_comm (pwR K (c 0) (ee k))]; exact a1
      have b1 := O.mul_le_mul_right _ _ _ pm hB0
      exact O.le_trans _ _ _ a1' b1
    have t1 := O.mul_le_mul_right _ _ _ m1 hE
    have t2 := O.mul_le_mul_right _ _ _ (O.add_le_add _ _ _ _ m2 m2) hD
    -- assemble
    have e2 : pwR K (c 0) (ee (k + 1)) = K.mul (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) (c 0) := by
      show K.mul (pwR K (c 0) (ee k + ee k)) (c 0) = _
      rw [GKS.pwR_add]
    rw [e2]
    show O.le _ (K.add _ (K.add (K.add (K.mul (pwR K B (ee k + ee k)) E)
      (K.mul (K.add (pwR K B (ee k + 1)) (pwR K B (ee k + 1))) (De K B E k))) (K.mul (De K B E k) (De K B E k))))
    generalize De K B E k = D at hD t2 ⊢
    generalize pwR K (c 0) (ee k) = P at hc0k hQ s2 m1 m2 t1 t2 ⊢
    generalize c (ee k + 1) = a at s2 m2 t2 ⊢
    generalize c ((ee k + 1) + (ee k + 1)) = b at s2 ⊢
    generalize pwR K B (ee k + ee k) = U at m1 t1 ⊢
    generalize pwR K B (ee k + 1) = V at m2 t2 ⊢
    generalize c 0 = z at s2 ⊢
    have L := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ s2 t2) (O.le_refl (K.mul D D))
    have M := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _
      (O.le_refl (K.mul (K.mul z b) (K.mul P P))) t1) (O.le_refl (K.mul (K.add V V) D))) (O.le_refl (K.mul D D))
    have e1 : K.mul (K.add (K.mul P a) D) (K.add (K.mul P a) D) =
        K.add (K.add (K.mul (K.mul a a) (K.mul P P)) (K.mul (K.add (K.mul P a) (K.mul P a)) D)) (K.mul D D) := by
      lib_ring
    have e2 : K.add (K.add (K.mul (K.add (K.mul z b) E) (K.mul P P)) (K.mul (K.add V V) D)) (K.mul D D) =
        K.add (K.add (K.add (K.mul (K.mul z b) (K.mul P P)) (K.mul (K.mul P P) E)) (K.mul (K.add V V) D)) (K.mul D D) := by
      lib_ring
    have e3 : K.add (K.add (K.add (K.mul (K.mul z b) (K.mul P P)) (K.mul U E)) (K.mul (K.add V V) D)) (K.mul D D) =
        K.add (K.mul (K.mul (K.mul P P) z) b) (K.add (K.add (K.mul U E) (K.mul (K.add V V) D)) (K.mul D D)) := by
      lib_ring
    rw [e2] at L
    rw [e1, ← e3]
    exact O.le_trans _ _ _ L M

/-- the constant of the error: D_k ≤ K_k E -/
def Kc (B : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (K.add (pwR K B (ee k + ee k)) (K.mul (K.add (pwR K B (ee k + 1)) (pwR K B (ee k + 1))) (Kc B k)))
      (K.mul (Kc B k) (Kc B k))

theorem Kc_nn (h1 : O.le K.zero K.one) (B : R) (hB : O.le K.zero B) : ∀ k, O.le K.zero (Kc K B k)
  | 0 => O.le_refl _
  | k + 1 => by
    have d := Kc_nn h1 B hB k
    have p1 := AreaLower.pw_nn K O B hB h1 (ee k + ee k)
    have p2 := AreaLower.pw_nn K O B hB h1 (ee k + 1)
    exact nn_add K O _ _ (nn_add K O _ _ p1 (O.mul_nonneg _ _ (nn_add K O _ _ p2 p2) d)) (O.mul_nonneg _ _ d d)

/-- **the error is linear in E for E ≤ 1** -/
theorem De_le (h1 : O.le K.zero K.one) (B E : R) (hB : O.le K.zero B) (hE : O.le K.zero E) (hE1 : O.le E K.one) :
    ∀ k, O.le (De K B E k) (K.mul (Kc K B k) E)
  | 0 => by
    show O.le K.zero (K.mul K.zero E)
    rw [DetChain.zero_mul']; exact O.le_refl _
  | k + 1 => by
    have ih := De_le h1 B E hB hE hE1 k
    have hD := De_nn K O h1 B E hB hE k
    have hK := Kc_nn K O h1 B hB k
    have p2 := AreaLower.pw_nn K O B hB h1 (ee k + 1)
    have a := O.mul_le_mul_right _ _ _ ih (nn_add K O _ _ p2 p2)
    have b := sq_mono K O _ _ hD ih
    have ee1 : O.le (K.mul E E) (K.mul K.one E) := O.mul_le_mul_right _ _ _ hE1 hE
    have c := O.mul_le_mul_right _ _ _ ee1 (O.mul_nonneg _ _ hK hK)
    show O.le (K.add (K.add (K.mul (pwR K B (ee k + ee k)) E)
      (K.mul (K.add (pwR K B (ee k + 1)) (pwR K B (ee k + 1))) (De K B E k))) (K.mul (De K B E k) (De K B E k)))
      (K.mul (K.add (K.add (pwR K B (ee k + ee k)) (K.mul (K.add (pwR K B (ee k + 1)) (pwR K B (ee k + 1))) (Kc K B k)))
        (K.mul (Kc K B k) (Kc K B k))) E)
    generalize De K B E k = D at ih hD a b ⊢
    generalize Kc K B k = Q at ih hK a b c ⊢
    generalize pwR K B (ee k + ee k) = U
    generalize pwR K B (ee k + 1) = V at p2 a ⊢
    have L := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.mul U E)) a)
      (O.le_trans _ _ _ b (by
        have e : K.mul (K.mul Q E) (K.mul Q E) = K.mul (K.mul E E) (K.mul Q Q) := by lib_ring
        rw [e]; exact c))
    have e2 : K.add (K.add (K.mul U E) (K.mul (K.mul Q E) (K.add V V))) (K.mul (K.mul K.one E) (K.mul Q Q)) =
        K.mul (K.add (K.add U (K.mul (K.add V V) Q)) (K.mul Q Q)) E := by lib_ring
    have e1 : K.add (K.add (K.mul U E) (K.mul D (K.add V V))) (K.mul D D) =
        K.add (K.add (K.mul U E) (K.mul (K.add V V) D)) (K.mul D D) := by lib_ring
    rw [e2] at L; rw [← e1]; exact L

end CSIterE

#print axioms CSIterE.nn_add
#print axioms CSIterE.De_nn
#print axioms CSIterE.cs_iterE
#print axioms CSIterE.Kc_nn
#print axioms CSIterE.De_le
