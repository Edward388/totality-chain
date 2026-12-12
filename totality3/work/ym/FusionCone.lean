/-
  ym/FusionCone — T45C-CL1-G-b step 1: the bond-moving half of a Migdal step on an abstract fusion ring keeps a
  positive cone of character coefficients, for every compact group (no SU(2) fusion rule used).
  Data on L irreducibles: levels l_i, dimensions d_i ≥ 0, fusion multiplicities N_{ijk} ≥ 0 (χ_i χ_j = Σ_k N_{ijk} χ_k)
  with the dimension bound Σ_{i<L} d_i N_{ijk} ≤ d_k d_j (the truncation of the identity Σ_i d_i N_{ijk} = d_k d_j) and the level rule N_{ijk} = 0 unless l_k ≤ l_i + l_j.
  Weights w = Σ b_i d_i χ_i in the cone 0 ≤ b_i ≤ y^{2 l_i} (0 ≤ y ≤ 1).  The product w w′ has
      P_k = Σ_{i,j} b_i b′_j d_i d_j N_{ijk}   (= d_k × its normalised coefficient),
  and
      0 ≤ P_k ≤ d_k y^{l_k} C(y),     C(y) = Σ_j d_j² y^{l_j},
  so the normalised coefficient is ≤ C(y) y^{l_k}: the cone exponent halves and the constant C(y) (finite by the
  polynomial growth of dimensions) appears — the general form of the SU(2) condition s⁴ ≥ 4r³ of ym/MigdalCone.
    sumR_mono, pw_anti     finite sums and powers of y ≤ 1
    term_le                one term: b_i b′_j d_i d_j N_{ijk} ≤ y^{l_k} y^{l_j} d_j (d_i N_{ijk})
    prod_cone              the statement above
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonLim

namespace FusionCone

open YMChain LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumR_mono (f g : Nat → R) (h : ∀ k, O.le (f k) (g k)) : ∀ n, O.le (sumR K f n) (sumR K g n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (sumR_mono f g h n) (h n)

theorem pw_anti (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (a c : Nat) :
    O.le (pwR K y (a + c)) (pwR K y a) := by
  rw [GKS.pwR_add]
  have p := AreaLower.pw_nn K O y hy0 h1 a
  have q := GapWilsonLim.pw_le1 K O h1 y hy0 hy1 c
  have s := O.mul_le_mul_right _ _ _ q p
  rw [K.one_mul, K.mul_comm (pwR K y c)] at s
  exact s

/-- abstract fusion data on L irreducibles -/
structure Fus (L : Nat) where
  lev : Nat → Nat
  d : Nat → R
  N : Nat → Nat → Nat → R
  d_nn : ∀ i, O.le K.zero (d i)
  N_nn : ∀ i j k, O.le K.zero (N i j k)
  dim : ∀ j k, O.le (sumR K (fun i => K.mul (d i) (N i j k)) L) (K.mul (d k) (d j))
  lev_rule : ∀ i j k, N i j k = K.zero ∨ lev k ≤ lev i + lev j

variable {L : Nat} (Φ : Fus K O L)

/-- one term of the product coefficient -/
theorem term_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (b b' : Nat → R)
    (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (pwR K y (Φ.lev i + Φ.lev i)))
    (hb0' : ∀ i, O.le K.zero (b' i)) (hb' : ∀ i, O.le (b' i) (pwR K y (Φ.lev i + Φ.lev i))) (i j k : Nat) :
    O.le (K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k)))
      (K.mul (K.mul (K.mul (pwR K y (Φ.lev k)) (pwR K y (Φ.lev j))) (Φ.d j)) (K.mul (Φ.d i) (Φ.N i j k))) := by
  have hD : O.le K.zero (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (Φ.d_nn i) (Φ.d_nn j)) (Φ.N_nn i j k)
  have e1 : K.mul (K.mul (K.mul (pwR K y (Φ.lev k)) (pwR K y (Φ.lev j))) (Φ.d j)) (K.mul (Φ.d i) (Φ.N i j k)) =
      K.mul (K.mul (pwR K y (Φ.lev k)) (pwR K y (Φ.lev j))) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k)) := by
    lib_ring
  rw [e1]
  cases Φ.lev_rule i j k with
  | inl hz =>
    rw [hz]
    have z : ∀ u : R, K.mul u (K.mul (K.mul (Φ.d i) (Φ.d j)) K.zero) = K.zero := fun u => by lib_ring
    rw [z, z]; exact O.le_refl _
  | inr hl =>
    -- b_i b'_j ≤ y^{2l_i + 2l_j} ≤ y^{l_k + l_j}
    have p1 := O.mul_le_mul_right _ _ _ (hb i) (hb0' j)
    have p2 := O.mul_le_mul_right _ _ _ (hb' j) (AreaLower.pw_nn K O y hy0 h1 (Φ.lev i + Φ.lev i))
    rw [K.mul_comm (b' j)] at p2
    have p12 := O.le_trans _ _ _ p1 p2
    obtain ⟨m, hm⟩ := Nat.le.dest hl
    have ex : (Φ.lev j + Φ.lev j) + (Φ.lev i + Φ.lev i) = (Φ.lev k + Φ.lev j) + (m + Φ.lev i) := by
      have r1 : (Φ.lev k + Φ.lev j) + (m + Φ.lev i) = (Φ.lev k + m) + (Φ.lev j + Φ.lev i) := by lib_nat
      rw [r1, hm]; lib_nat
    have pa := pw_anti K O h1 y hy0 hy1 (Φ.lev k + Φ.lev j) (m + Φ.lev i)
    rw [← ex, GKS.pwR_add K y (Φ.lev j + Φ.lev j) (Φ.lev i + Φ.lev i), GKS.pwR_add K y (Φ.lev k) (Φ.lev j)] at pa
    have q := O.le_trans _ _ _ p12 pa
    exact O.mul_le_mul_right _ _ _ q hD

/-- **the product of two cone weights** -/
theorem prod_cone (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (b b' : Nat → R)
    (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (pwR K y (Φ.lev i + Φ.lev i)))
    (hb0' : ∀ i, O.le K.zero (b' i)) (hb' : ∀ i, O.le (b' i) (pwR K y (Φ.lev i + Φ.lev i))) (k : Nat) :
    O.le (sumR K (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k))) L) L)
      (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k))) (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L)) := by
  have inner : ∀ j, O.le (sumR K (fun i => K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k))) L)
      (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k))) (K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j)))) := fun j => by
    have s0 := sumR_mono K O _ _ (fun i => term_le K O Φ h1 y hy0 hy1 b b' hb0 hb hb0' hb' i j k) L
    rw [sumR_smul] at s0
    have ha : O.le K.zero (K.mul (K.mul (pwR K y (Φ.lev k)) (pwR K y (Φ.lev j))) (Φ.d j)) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (AreaLower.pw_nn K O y hy0 h1 _) (AreaLower.pw_nn K O y hy0 h1 _)) (Φ.d_nn j)
    have dm := ExpProdTail.mul_le_l K O _ ha (Φ.dim j k)
    have s := O.le_trans _ _ _ s0 dm
    have e : K.mul (K.mul (K.mul (pwR K y (Φ.lev k)) (pwR K y (Φ.lev j))) (Φ.d j)) (K.mul (Φ.d k) (Φ.d j)) =
        K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k))) (K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) := by lib_ring
    rw [e] at s; exact s
  have s := sumR_mono K O _ _ inner L
  rw [sumR_smul] at s
  exact s

theorem prod_nn (b b' : Nat → R) (hb0 : ∀ i, O.le K.zero (b i)) (hb0' : ∀ i, O.le K.zero (b' i)) (k : Nat) :
    O.le K.zero (sumR K (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k))) L) L) :=
  ExpProdTail.sumR_nn K O _ (fun j => ExpProdTail.sumR_nn K O _ (fun i => O.mul_nonneg _ _ (O.mul_nonneg _ _ (hb0 i) (hb0' j))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Φ.d_nn i) (Φ.d_nn j)) (Φ.N_nn i j k))) L) L

end FusionCone

#print axioms FusionCone.sumR_mono
#print axioms FusionCone.pw_anti
#print axioms FusionCone.term_le
#print axioms FusionCone.prod_cone
#print axioms FusionCone.prod_nn
