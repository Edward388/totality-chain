/-
  lib/AQn.lean — T46 shared library (G2453, for agent1 T48 (multiplicativity of the CM coefficients at inert primes)):
  for an inert prime q (d ∤ q) and any n:
    scal_cancel   (q, 0)·a = (q, 0)·b ⇒ a = b    (q ≠ 0)
    a_qqn         a(q² n) = a(q²) a(n)          (every element of norm q² n is (q, 0)·γ with N γ = n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APn

namespace LibAQn
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibFactorStrict LibEuclidO LibNormFactor LibInertPow LibInertA LibPiDvd
  LibApq LibAPn LibPrimeRepUnique

theorem int_cancel {q a b : Int} (hq : q ≠ 0) (h : q * a = q * b) : a = b := by
  have h0 : q * (a - b) = 0 := by
    have : q * (a - b) = q * a - q * b := by lib_int
    rw [this, h]; lib_int
  cases int_mul_zero h0 with
  | inl e => exact absurd e hq
  | inr e =>
    calc a = (a - b) + b := by lib_int
      _ = 0 + b := by rw [e]
      _ = b := by lib_int

theorem scal_cancel (K q : Int) (hq : q ≠ 0) : ∀ a b : Int × Int, mul K (q, 0) a = mul K (q, 0) b → a = b
  | (a1, a2), (b1, b2), h => by
    rw [← scal_eq K q a1 a2, ← scal_eq K q b1 b2] at h
    exact pair_eq (int_cancel hq (congrArg Prod.fst h)) (int_cancel hq (congrArg Prod.snd h))

theorem neg_cancel (K q : Int) (hq : q ≠ 0) (a b : Int × Int) (h : mul K (neg (q, 0)) a = mul K (neg (q, 0)) b) : a = b := by
  rw [mul_neg_left, mul_neg_left] at h
  have h' : mul K (q, 0) a = mul K (q, 0) b := by
    have := congrArg neg h
    rw [neg_neg', neg_neg'] at this; exact this
  exact scal_cancel K q hq a b h'

/-- the normalized elements of norm q² n are aS(q²) times those of norm n (q inert). -/
theorem qqn_mem (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) (n : Nat) :
    (aS k e (q * q) = ((q : Int), 0) ∨ aS k e (q * q) = neg ((q : Int), 0)) ∧
    (∀ a b, mul ((k + 2 : Nat) : Int) (aS k e (q * q)) a = mul ((k + 2 : Nat) : Int) (aS k e (q * q)) b → a = b) ∧
    (∀ g, g ∈ nrmL k e (q * q * n) ↔ g ∈ mapM ((k + 2 : Nat) : Int) (aS k e (q * q)) (nrmL k e n)) := by
  have hD := prime_of_table h1d hp
  have hq0 : (q : Int) ≠ 0 := fun h => by
    have : q = 0 := Int.ofNat.inj h
    rw [this] at h1; exact Nat.not_succ_le_zero 1 h1
  obtain ⟨s, hs, hsN, hsa⟩ := a_inert_sq k e h1d hp hn hpm q h1 hI hqd
  have hsNorm : Nm ((k + 2 : Nat) : Int) s = ((q * q : Nat) : Int) := by
    cases hs with
    | inl e1 => rw [e1]; exact norm_q0 _ (q : Int)
    | inr e1 => rw [e1]; show N _ (-(q : Int)) (-0) = _; unfold N; show _ = (q : Int) * (q : Int); lib_int
  have hinj : ∀ a b, mul ((k + 2 : Nat) : Int) s a = mul ((k + 2 : Nat) : Int) s b → a = b := fun a b h => by
    cases hs with
    | inl e1 => rw [e1] at h; exact scal_cancel _ _ hq0 a b h
    | inr e1 => rw [e1] at h; exact neg_cancel _ _ hq0 a b h
  have mem : ∀ g, g ∈ nrmL k e (q * q * n) ↔ g ∈ mapM ((k + 2 : Nat) : Int) s (nrmL k e n) := fun g => by
    refine (nrmL_iff k e (q * q * n) g).trans ⟨fun ⟨hg1, hg2⟩ => ?_, fun hg => ?_⟩
    · obtain ⟨x, y⟩ := g
      have hN : N ((k + 2 : Nat) : Int) x y = (q : Int) * ((q : Int) * (n : Int)) := by
        rw [show (q : Int) * ((q : Int) * (n : Int)) = ((q * q * n : Nat) : Int) by
          show (q : Int) * ((q : Int) * (n : Int)) = (q : Int) * (q : Int) * (n : Int); lib_int]
        exact hg1
      obtain ⟨a, b, ha, hb, e1⟩ := split_q _ q hI x y _ hN
      obtain ⟨c, hc⟩ := nonneg_N k a b
      have hcn : c = n := by
        rw [hN, hc] at e1
        have e2 : (q * q) * n = (q * q) * c := by
          apply Int.ofNat.inj
          show (q : Int) * (q : Int) * (n : Int) = (q : Int) * (q : Int) * (c : Int)
          rw [← e1]; lib_int
        have hq : 0 < q * q := Nat.mul_pos (Nat.lt_trans (Nat.succ_pos 0) h1) (Nat.lt_trans (Nat.succ_pos 0) h1)
        exact (Nat.eq_of_mul_eq_mul_left hq e2).symm
      rw [hcn] at hc
      have hγN : Nm ((k + 2 : Nat) : Int) (a, b) = (n : Int) := hc
      have hxy : ((x, y) : Int × Int) = mul ((k + 2 : Nat) : Int) ((q : Int), 0) (a, b) := by
        rw [ha, hb]; exact scal_eq _ _ a b
      -- re-sign the cofactor to match s
      have hγ' : ∃ γ : Int × Int, ((x, y) : Int × Int) = mul ((k + 2 : Nat) : Int) s γ ∧ Nm ((k + 2 : Nat) : Int) γ = (n : Int) := by
        cases hs with
        | inl e1 => exact ⟨(a, b), by rw [e1]; exact hxy, hγN⟩
        | inr e1 =>
          refine ⟨neg (a, b), by rw [e1, mul_neg_left, mul_neg, neg_neg']; exact hxy, ?_⟩
          show N _ (-a) (-b) = _; rw [← hγN]; show N _ (-a) (-b) = N _ a b; unfold N; lib_int
      obtain ⟨γ, hγ, hγN'⟩ := hγ'
      have hγn : Nrm (e + 1) ((k + 2 : Nat) : Int) γ := nrm_cof e h1d hp hn hpm _ hK s γ hsN (hγ ▸ hg2)
      exact (mem_mapM _ _ _ _).2 ⟨γ, (nrmL_iff k e n γ).2 ⟨hγN', hγn⟩, hγ⟩
    · obtain ⟨γ, hγ, e1⟩ := (mem_mapM _ _ _ g).1 hg
      obtain ⟨hγ1, hγ2⟩ := (nrmL_iff k e n γ).1 hγ
      rw [e1]
      exact ⟨by rw [norm_mul', hsNorm, hγ1]; rfl, nrm_mul hD _ hK _ _ hsN hγ2⟩
  rw [hsa]
  exact ⟨hs, hinj, mem⟩

/-- **a(q² n) = a(q²) a(n) for inert q.** -/
theorem a_qqn (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) (n : Nat) :
    aS k e (q * q * n) = mul ((k + 2 : Nat) : Int) (aS k e (q * q)) (aS k e n) := by
  obtain ⟨_, hinj, mem⟩ := qqn_mem k e h1d hp hn hpm hK q h1 hI hqd n
  have hs' := sum_eq _ (nd_nrmL k e (q * q * n)) _ (nd_mapM _ _ hinj _ (nd_nrmL k e n)) mem
  show sumL (nrmL k e (q * q * n)) = _
  rw [hs', sum_mapM]
  rfl

end LibAQn

#print axioms LibAQn.int_cancel
#print axioms LibAQn.scal_cancel
#print axioms LibAQn.qqn_mem
#print axioms LibAQn.a_qqn

#print axioms LibAQn.neg_cancel
