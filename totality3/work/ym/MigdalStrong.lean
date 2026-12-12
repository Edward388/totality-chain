/-
  ym/MigdalStrong — T45, b1q (Migdal coefficient inequality, step 1): the 4D Migdal map contracts the fundamental
  coefficient at strong coupling, on the Wilson family.

  On Wilson weights e^{β tr U/2} bond moving by b^{d−2} = 4 (b = 2, d = 4) multiplies β by 4 (e^{a}e^{b} = e^{a+b}), and
  decimation raises the normalised coefficient to the power b² = 4, so the 4D Migdal map on the fundamental coefficient
  is a₁(β) ↦ a₁(4β)⁴ with a₁ = c₁/(2c₀) (S3: c_n = Σ_k t^{n+2k}/(n+2k)! P(n+2k,0,n), t = β/2). With truncations at any
  K + 1 terms:
    gsum_le_two    0 ≤ r ≤ ½ ⇒ Σ_{k<K} r^k ≤ 2
    bS_le          Σ_k t^{n+2k}/(n!k!k!) ≤ t^n Σ_k (t²)^k
    c0_le_two, c1_le, c1_ge   c₀(t) ≤ 2, c₁(T) ≤ 2T, c₁(t) ≥ t  (t², T² ≤ ½)
    migdal4_strong for 16 t ≤ 1 (β ≤ 1/8) and T = 4t:  c₁(T)⁴ · 2c₀(t) ≤ ½ · c₁(t) · (2c₀(T))⁴,
                   i.e. a₁(4β)⁴ ≤ ½ a₁(β): the Migdal map at least halves the fundamental coefficient.
  (At weak coupling the factor tends to 1, R7d/R7e; the remaining b1q target is the middle range.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Migdal

namespace MigdalStrong

open YMChain LinkIntegral SU2Haar SU2Char SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def two : R := K.add K.one K.one

def gsum (r : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gsum r n) (pwR K r n)

theorem gsum_exact (r : R) : ∀ n, K.add (K.mul (K.add K.one (K.neg r)) (gsum K r n)) (pwR K r n) = K.one
  | 0 => by show K.add (K.mul _ K.zero) K.one = K.one; rw [DetChain.mul_zero, K.zero_add]
  | n + 1 => by
    have ih := gsum_exact r n
    show K.add (K.mul (K.add K.one (K.neg r)) (K.add (gsum K r n) (pwR K r n))) (K.mul (pwR K r n) r) = K.one
    have e : K.add (K.mul (K.add K.one (K.neg r)) (K.add (gsum K r n) (pwR K r n))) (K.mul (pwR K r n) r)
        = K.add (K.mul (K.add K.one (K.neg r)) (gsum K r n)) (pwR K r n) := by lib_ring
    rw [e, ih]

theorem gsum_nn (h1 : O.le K.zero K.one) (r : R) (hr : O.le K.zero r) : ∀ n, O.le K.zero (gsum K r n)
  | 0 => O.le_refl _
  | n + 1 => by
    have := O.add_le_add _ _ _ _ (gsum_nn h1 r hr n) (AreaLower.pw_nn K O r hr h1 n)
    rw [K.zero_add] at this; exact this

/-- **0 ≤ r ≤ ½ ⇒ Σ_{k<n} r^k ≤ 2.** -/
theorem gsum_le_two (h1 : O.le K.zero K.one) (h r : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (hr : O.le K.zero r) (hrh : O.le r h) (n : Nat) : O.le (gsum K r n) (two K) := by
  -- h · gsum ≤ (1 − r) gsum ≤ 1
  have e := gsum_exact K r n
  have g0 := gsum_nn K O h1 r hr n
  have hr1 : O.le h (K.add K.one (K.neg r)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) (O.add_le_add _ _ _ _ hrh (O.le_refl (K.neg r)))
    have e1 : K.add h (K.add r (K.neg r)) = h := by rw [K.add_neg, DetChain.add_zero']
    have e2 : K.add h (K.add h (K.neg r)) = K.add K.one (K.neg r) := by rw [← K.add_assoc, hh]
    rw [e1, e2] at this; exact this
  have s1 := O.mul_le_mul_right _ _ _ hr1 g0
  have s2 : O.le (K.mul (K.add K.one (K.neg r)) (gsum K r n)) K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add K.one (K.neg r)) (gsum K r n))) (AreaLower.pw_nn K O r hr h1 n)
    rw [DetChain.add_zero', e] at this; exact this
  have s3 := O.le_trans _ _ _ s1 s2
  -- gsum = (h + h) gsum ≤ 1 + 1
  have := O.add_le_add _ _ _ _ s3 s3
  have e3 : K.add (K.mul h (gsum K r n)) (K.mul h (gsum K r n)) = gsum K r n := by
    rw [← DetChain.right_distrib, hh, K.one_mul]
  rw [e3] at this; exact this

theorem ne_of_one_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.one x) : x ≠ K.zero :=
  fun e => h10 (O.le_antisymm _ _ (by rw [← e]; exact hx) h1)

theorem inv_le_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.one x) :
    O.le (F.inv x) K.one := by
  have x0 : O.le K.zero x := O.le_trans _ _ _ h1 hx
  have hx0 := ne_of_one_le K O h1 h10 x hx
  have := O.mul_le_mul_right _ _ _ hx (F.inv_pos x x0 hx0)
  rw [K.one_mul, F.mul_inv x hx0] at this; exact this

/-- termwise: t^{n+2k}/(n!k!k!) ≤ t^n (t²)^k -/
theorem bnd_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n k : Nat) :
    O.le (bnd K O F t n k) (K.mul (pwR K t n) (pwR K (K.mul t t) k)) := by
  have pf := pos_of_ge_one K O h1 h10 (fact n * fact k * fact k)
    (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos k)) (fact_pos k))
  have g1 : O.le K.one (cN K (fact n * fact k * fact k)) := by
    have := cN_mono K O h1 1 _ (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos k)) (fact_pos k))
    rw [cN_one] at this; exact this
  have i1 := inv_le_one K O F h1 h10 _ g1
  have pn := AreaLower.pw_nn K O t ht h1 (n + 2 * k)
  have := O.mul_le_mul_right _ _ _ i1 pn
  rw [K.one_mul, K.mul_comm] at this
  have eq : pwR K t (n + 2 * k) = K.mul (pwR K t n) (pwR K (K.mul t t) k) := by
    have e2 : 2 * k = k + k := by lib_nat
    rw [e2, GKS.pwR_add, GKS.pwR_add, GKS2.pwR_mul]
  show O.le (K.mul (pwR K t (n + 2 * k)) (F.inv (cN K (fact n * fact k * fact k)))) _
  rw [eq]; rw [eq] at this; exact this

theorem bS_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n : Nat) :
    ∀ Kk, O.le (bS K O F t n Kk) (K.mul (pwR K t n) (gsum K (K.mul t t) Kk))
  | 0 => by show O.le K.zero (K.mul _ K.zero); rw [DetChain.mul_zero]; exact O.le_refl _
  | Kk + 1 => by
    have := O.add_le_add _ _ _ _ (bS_le h1 h10 t ht n Kk) (bnd_le K O F h1 h10 t ht n Kk)
    show O.le (K.add (bS K O F t n Kk) (bnd K O F t n Kk)) (K.mul (pwR K t n) (K.add (gsum K (K.mul t t) Kk) (pwR K (K.mul t t) Kk)))
    rw [K.distrib]; exact this

/-- `c₀(t) ≤ 2` for t² ≤ ½ -/
theorem c0_le_two (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h t : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (ht : O.le K.zero t) (htt : O.le (K.mul t t) h) (Kk : Nat) :
    O.le (cS K O F t 0 Kk) (two K) := by
  have a := O.le_trans _ _ _ (c_bound K O F h1 h10 t ht 0 Kk) (bS_le K O F h1 h10 t ht 0 Kk)
  rw [show pwR K t 0 = K.one from rfl, K.one_mul] at a
  exact O.le_trans _ _ _ a (gsum_le_two K O h1 h (K.mul t t) hh h0 (O.mul_nonneg _ _ ht ht) htt Kk)

/-- `c₁(T) ≤ 2T` for T² ≤ ½ -/
theorem c1_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h T : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (hT : O.le K.zero T) (hTT : O.le (K.mul T T) h) (Kk : Nat) :
    O.le (cS K O F T 1 Kk) (K.mul T (two K)) := by
  have a := O.le_trans _ _ _ (c_bound K O F h1 h10 T hT 1 Kk) (bS_le K O F h1 h10 T hT 1 Kk)
  rw [show pwR K T 1 = K.mul K.one T from rfl, K.one_mul] at a
  have g := gsum_le_two K O h1 h (K.mul T T) hh h0 (O.mul_nonneg _ _ hT hT) hTT Kk
  have := O.mul_le_mul_right _ _ _ g hT
  rw [K.mul_comm (gsum K (K.mul T T) Kk) T, K.mul_comm (two K) T] at this
  exact O.le_trans _ _ _ a this

/-- `c₁(t) ≥ t` -/
theorem c1_ge (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) :
    ∀ Kk, O.le t (cS K O F t 1 (Kk + 1))
  | 0 => by
    have e : term K O F t 1 0 = t := by
      show K.mul (K.mul (K.mul K.one t) (F.inv (cN K (fact 1)))) (cN K (P 1 0 1)) = t
      have f1 : fact 1 = 1 := rfl
      have p1 : P 1 0 1 = 1 := rfl
      rw [f1, p1, cN_one, ← inv_uniq K O F K.one K.one h10 (K.one_mul K.one), K.one_mul, K.mul_comm, K.one_mul,
        K.mul_comm, K.one_mul]
    show O.le t (K.add K.zero (term K O F t 1 0))
    rw [e, K.zero_add]; exact O.le_refl _
  | Kk + 1 => by
    have := O.add_le_add _ _ _ _ (c1_ge h1 h10 t ht Kk) (term_nn K O F h1 h10 t ht 1 (Kk + 1))
    rw [DetChain.add_zero'] at this; exact this

/-- **The 4D Migdal map halves the fundamental coefficient at strong coupling** (Wilson family, β ≤ 1/8):
  with t = β/2, T = 4t, c's truncated at Kk + 1 terms,  c₁(T)⁴ · 2c₀(t) ≤ ½ · c₁(t) · (2c₀(T))⁴. -/
theorem migdal4_strong (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h t : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (ht : O.le K.zero t)
    (h16 : O.le (K.mul (K.mul (two K) (two K)) (K.mul (K.mul (two K) (two K)) t)) K.one) (Kk : Nat) :
    let T := K.mul (K.mul (two K) (two K)) t
    O.le (K.mul (pwR K (cS K O F T 1 (Kk + 1)) 4) (K.mul (two K) (cS K O F t 0 (Kk + 1))))
      (K.mul (K.mul h (cS K O F t 1 (Kk + 1))) (pwR K (K.mul (two K) (cS K O F T 0 (Kk + 1))) 4)) := by
  intro T
  have t0 : O.le K.zero (two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have t1 : O.le K.one (two K) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this
  have T0 : O.le K.zero T := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) ht
  -- 16 t ≤ 1 ⇒ t ≤ 1, T ≤ 1/4: T², t² ≤ ½
  let s16 := K.mul (K.mul (two K) (two K)) (K.mul (K.mul (two K) (two K)) t)
  have hs0 : O.le K.zero s16 := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) T0
  -- T ≤ T·4 = 16t·... use: T·T ≤ T·(4T) = (16 t)·T ≤ T ≤ ... ≤ h needs T ≤ h; from 16t ≤ 1: 4T ≤ 1 ⇒ T ≤ ¼ ≤ h
  have T4 : O.le (K.mul (K.mul (two K) (two K)) T) K.one := h16
  have Tle1 : O.le T K.one := by
    have g : O.le T (K.mul (K.mul (two K) (two K)) T) := by
      have := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ t1 (by
        have := O.mul_le_mul_right _ _ _ t1 t0; rw [K.one_mul] at this; exact this)) T0
      rw [K.one_mul] at this; exact this
    exact O.le_trans _ _ _ g T4
  -- T·T ≤ h: 4T ≤ 1 ⇒ T·T·4 ≤ T ≤ 1 ⇒ (h+h)(h+h)·TT ≤ 1 ... simpler: TT·(2·2) ≤ T·1 ≤ 1, and 2h = 1 ⇒ TT ≤ h·h·... 
  have TT : O.le (K.mul T T) h := by
    -- T·T·(2·2) = T·(4T) ≤ T ≤ 1, and multiplying by h·h: T·T ≤ h·h ≤ h
    have a := O.mul_le_mul_right _ _ _ T4 T0
    rw [K.one_mul] at a
    have b := O.le_trans _ _ _ a Tle1
    have hh0 : O.le K.zero (K.mul h h) := O.mul_nonneg _ _ h0 h0
    have c := O.mul_le_mul_right _ _ _ b hh0
    have e1 : K.mul (K.mul (K.mul (K.mul (two K) (two K)) T) T) (K.mul h h) = K.mul (K.mul T T) (K.mul (K.mul (two K) h) (K.mul (two K) h)) := by lib_ring
    have th : K.mul (two K) h = K.one := by show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
    have e2 : K.mul K.one (K.mul h h) = K.mul h h := K.one_mul _
    have e3 : K.mul (K.mul T T) (K.mul K.one K.one) = K.mul T T := by lib_ring
    rw [e1, th, e2, e3] at c
    refine O.le_trans _ _ _ c ?_
    have hle : O.le h K.one := by
      have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
    have := O.mul_le_mul_right _ _ _ hle h0
    rw [K.one_mul] at this; exact this
  have tt : O.le (K.mul t t) h := by
    have tT : O.le t T := by
      have := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ t1 (by
        have := O.mul_le_mul_right _ _ _ t1 t0; rw [K.one_mul] at this; exact this)) ht
      rw [K.one_mul] at this; exact this
    have := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ tT ht) (by
      have := O.mul_le_mul_right _ _ _ tT T0; rw [K.mul_comm t T] at this; exact this)
    exact O.le_trans _ _ _ this TT
  -- bounds
  have c1T := c1_le K O F h1 h10 h T hh h0 T0 TT (Kk + 1)
  have c1T0 := cS_nn K O F h1 h10 T T0 1 (Kk + 1)
  have c0t := c0_le_two K O F h1 h10 h t hh h0 ht tt (Kk + 1)
  have c0T := c0_ge_one K O F h1 h10 T T0 Kk
  have c1t := c1_ge K O F h1 h10 t ht Kk
  -- LHS ≤ (2T)⁴ · 4
  have L1 := SU2Strong4D.pw_mono K O h1 _ _ c1T0 c1T 4
  have L2 : O.le (K.mul (two K) (cS K O F t 0 (Kk + 1))) (K.mul (two K) (two K)) := by
    have := O.mul_le_mul_right _ _ _ c0t t0; rw [K.mul_comm _ (two K), K.mul_comm (two K) (two K)] at this; exact this
  have L := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ L1 (O.mul_nonneg _ _ t0 (cS_nn K O F h1 h10 t ht 0 (Kk + 1))))
    (by have := O.mul_le_mul_right _ _ _ L2 (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ T0 t0) h1 4)
        rw [K.mul_comm _ (pwR K _ 4), K.mul_comm _ (pwR K _ 4)] at this; exact this)
  -- RHS ≥ h t 2⁴
  have R1 : O.le (pwR K (two K) 4) (pwR K (K.mul (two K) (cS K O F T 0 (Kk + 1))) 4) := by
    apply SU2Strong4D.pw_mono K O h1 _ _ t0
    have := O.mul_le_mul_right _ _ _ c0T t0; rw [K.one_mul, K.mul_comm] at this; exact this
  have R2 : O.le (K.mul h t) (K.mul h (cS K O F t 1 (Kk + 1))) := by
    have := O.mul_le_mul_right _ _ _ c1t h0; rw [K.mul_comm, K.mul_comm _ h] at this; exact this
  have Rb := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ R2 (AreaLower.pw_nn K O _ t0 h1 4))
    (by have := O.mul_le_mul_right _ _ _ R1 (O.mul_nonneg _ _ h0 (O.le_trans _ _ _ ht c1t))
        rw [K.mul_comm _ (K.mul h _), K.mul_comm _ (K.mul h _)] at this; exact this)
  -- numeric core: (2T)⁴ · 4 ≤ h t 2⁴, i.e. 16384 t⁴ ≤ 8 t
  refine O.le_trans _ _ _ L (O.le_trans _ _ _ ?_ Rb)
  -- (2T)^4·4 = (h·t·2^4) · (s16)^3 · h ... with s16 = 16 t ≤ 1
  have s3 : O.le (pwR K s16 3) K.one := by
    have := SU2Strong4D.pw_mono K O h1 _ _ hs0 h16 3; rw [SU2Strong4D.pw_one] at this; exact this
  have th : K.mul (two K) h = K.one := by show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have p4 : ∀ x : R, pwR K x 4 = K.mul (K.mul (K.mul (K.mul K.one x) x) x) x := fun x => rfl
  have p3 : ∀ x : R, pwR K x 3 = K.mul (K.mul (K.mul K.one x) x) x := fun x => rfl
  have core : K.mul (pwR K (K.mul T (two K)) 4) (K.mul (two K) (two K))
      = K.mul (K.mul (K.mul h t) (pwR K (two K) 4)) (K.mul (pwR K s16 3) h) := by
    calc K.mul (pwR K (K.mul T (two K)) 4) (K.mul (two K) (two K))
        = K.mul (K.mul (pwR K (K.mul T (two K)) 4) (K.mul (two K) (two K))) (K.mul (K.mul (two K) h) (K.mul (two K) h)) := by
          rw [th, K.one_mul, K.mul_comm _ K.one, K.one_mul]
      _ = K.mul (K.mul (K.mul h t) (pwR K (two K) 4)) (K.mul (pwR K s16 3) h) := by
          rw [p4, p4, p3]
          dsimp only [T, s16]
          lib_ring
  rw [core]
  have x1 : O.le (K.mul (pwR K s16 3) h) K.one := by
    have hle : O.le h K.one := by
      have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
    have := O.mul_le_mul_right _ _ _ s3 h0
    rw [K.one_mul] at this
    exact O.le_trans _ _ _ this hle
  have rn : O.le K.zero (K.mul (K.mul h t) (pwR K (two K) 4)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ h0 ht) (AreaLower.pw_nn K O _ t0 h1 4)
  have := O.mul_le_mul_right _ _ _ x1 rn
  rw [K.one_mul, K.mul_comm] at this
  exact this

end MigdalStrong

#print axioms MigdalStrong.gsum_le_two
#print axioms MigdalStrong.migdal4_strong
