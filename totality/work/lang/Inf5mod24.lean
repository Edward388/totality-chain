/-
  lang/Inf5mod24 — T43, cycle 214: infinitely many primes p ≡ 5 (mod 24); with cycles 207–213, Dirichlet for every class mod 24.

  m = Π_{j<B}(5j + 1)(5j + 2)(5j + 3)(5j + 4) (m² ≡ 1 mod 5), k = 168·m², i = k − 3. With A = i² + 6i + 7, B = i² + 4i + 2,
  C = i² + 5i + 5:  M = A² + B² = 2C² + 3 ≡ 5 (mod 24), ≡ 5 (mod 7), ≡ 3 (mod 5). Mod a prime factor q of M:
    B is invertible (q | A, B would give q | 7),  −1 = (A/B)²  (so q ≡ 1 mod 4, GaussSplit),  −6 = (2C)²;
    q ≡ 1 (mod 8): 2 = t² (TwoSupp.two_8m1), −3 = (2C/t)², so q ≡ 1 (mod 3) (Eisen.inert_neg3): q ≡ 1 (mod 24);
    q ≡ 5 (mod 8): q ≡ 1 (mod 3) would give −3 = z² (Eisen.split_neg3) and 2 = (2C/z)², against TwoSupp.two_8m5: q ≡ 5 (mod 24).
  M ≡ 5 forces a factor ≡ 5 (Inf17mod24.has_gen); q ≠ 5 (M ≡ 3 mod 5), and q ≤ B divides m, hence k = i + 3, hence C + 1, hence 5.
    sq_zero, mul5, m5, blk5, m5_sq, m5_dv, mk3, ab_id, classify5, allowed5, c12_gen, m24_gen, c7_gen, m7_gen, m5_gen, cq_gen, bound5, main5, k_gen, u_gen, v_gen, inf_5mod24
  The class 5 mod 24: split in ℚ(i) and ℚ(√6), inert in ℚ(√2), ℚ(√3), ℚ(√−2), ℚ(√−3).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inf11mod24

namespace Inf5mod24

open FTAChain ZMod InfSplit TwoSupp
open Inf3mod8 (two_eq sq_rem rem_sq)

/-- a² = 0 in 𝔽_q ⟹ a = 0. -/
theorem sq_zero (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (a : Zp (l + 1))
    (h : (ring (l + 1)).mul a a = (ring (l + 1)).zero) : a = (ring (l + 1)).zero := by
  cases Nat.decEq a.val (ring (l + 1)).zero.val with
  | isTrue h0 => exact Subtype.ext h0
  | isFalse h0 =>
    exfalso
    have hne : a ≠ (ring (l + 1)).zero := fun e => h0 (congrArg Subtype.val e)
    have hv := ZMod.inv_exists l hq a hne
    apply hne
    calc a = (ring (l + 1)).mul (ring (l + 1)).one a := ((ring (l + 1)).one_mul a).symm
      _ = (ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) a l) a) a := by rw [hv]
      _ = (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) a l) ((ring (l + 1)).mul a a) := by lib_ring
      _ = (ring (l + 1)).zero := by rw [h, DetChain.mul_zero]

theorem mul5 (a b r s : Nat) : (5 * a + r) * (5 * b + s) = 5 * (5 * a * b + a * s + r * b) + r * s := by lib_nat

/-- product of the numbers prime to 5 below 5B. -/
def m5 : Nat → Nat
  | 0 => 1
  | j + 1 => m5 j * ((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4))

theorem blk5 (j : Nat) : ∃ f, (5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4) = 5 * f + 4 := by
  have h1 := mul5 j j 1 2
  generalize 5 * j * j + j * 2 + 1 * j = x1 at h1
  have h2 := mul5 x1 j 2 3
  generalize 5 * x1 * j + x1 * 3 + 2 * j = x2 at h2
  have h3 := mul5 (x2 + 1) j 1 4
  generalize 5 * (x2 + 1) * j + (x2 + 1) * 4 + 1 * j = x3 at h3
  refine ⟨x3, ?_⟩
  rw [h1, show 5 * x1 + 1 * 2 = 5 * x1 + 2 from rfl, h2, show 5 * x2 + 2 * 3 = 5 * (x2 + 1) + 1 by lib_nat, h3]

theorem m5_sq : ∀ B, ∃ E, m5 B * m5 B = 5 * E + 1
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    match m5_sq j, blk5 j with
    | ⟨E, hE⟩, ⟨f, hf⟩ =>
      have e1 : m5 (j + 1) * m5 (j + 1) = (m5 j * m5 j) * (((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4)) * ((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4))) := by
        show (m5 j * ((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4))) * (m5 j * ((5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4))) = _
        generalize (5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4) = X
        lib_nat
      rw [e1, hE, hf]
      exact ⟨5 * E * (5 * f * f + 8 * f + 3) + E + (5 * f * f + 8 * f + 3), by lib_nat⟩

theorem m5_dv : ∀ B j r, j < B → 1 ≤ r → r ≤ 4 → Dv (5 * j + r) (m5 B)
  | 0, _, _, h, _, _ => absurd h (Nat.not_succ_le_zero _)
  | B + 1, j, r, h, h1, h4 => by
    show Dv (5 * j + r) (m5 B * ((5 * B + 1) * (5 * B + 2) * (5 * B + 3) * (5 * B + 4)))
    cases Nat.lt_or_ge j B with
    | inl hj => exact Inf17mod24.dv_mulr _ _ _ (m5_dv B j r hj h1 h4)
    | inr hj =>
      have e : j = B := Nat.le_antisymm (Nat.le_of_succ_le_succ h) hj
      subst e
      generalize m5 j = d
      match r, h1, h4 with
      | 0, h1, _ => exact absurd h1 (Nat.not_succ_le_zero 0)
      | 1, _, _ =>
        generalize 5 * j + 1 = y1; generalize 5 * j + 2 = y2; generalize 5 * j + 3 = y3; generalize 5 * j + 4 = y4
        exact ⟨d * y2 * y3 * y4, by lib_nat⟩
      | 2, _, _ =>
        generalize 5 * j + 1 = y1; generalize 5 * j + 2 = y2; generalize 5 * j + 3 = y3; generalize 5 * j + 4 = y4
        exact ⟨d * y1 * y3 * y4, by lib_nat⟩
      | 3, _, _ =>
        generalize 5 * j + 1 = y1; generalize 5 * j + 2 = y2; generalize 5 * j + 3 = y3; generalize 5 * j + 4 = y4
        exact ⟨d * y1 * y2 * y4, by lib_nat⟩
      | 4, _, _ =>
        generalize 5 * j + 1 = y1; generalize 5 * j + 2 = y2; generalize 5 * j + 3 = y3; generalize 5 * j + 4 = y4
        exact ⟨d * y1 * y2 * y3, by lib_nat⟩
      | r + 5, _, h4 => exact absurd h4 (fun h => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 r)) h))

theorem mk3 (l : Nat) : mk (l + 1) 3 = Eisen.three l := by
  show mk (l + 1) (1 + 2) = _
  rw [← PrimeOneModQ.mk_add (l + 1) 1 2, two_eq]; rfl

theorem ab_id (i : Nat) : (i * i + 6 * i + 7) * (i * i + 6 * i + 7) + (i * i + 4 * i + 2) * (i * i + 4 * i + 2)
    = 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 := by lib_nat

theorem quot5 (l : Nat) (y t c : Zp (l + 1)) (hy : (ring (l + 1)).mul y y = c) :
    (ring (l + 1)).mul ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) = (ring (l + 1)).mul c ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) (Frobenius.pw (ring (l + 1)) t l)) := by
  rw [← hy]; lib_ring

theorem cl_r1 (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (_hodd : ∀ c, l + 1 + 1 = 2 * c → False)
    (hl2 : 2 ≤ l) (w : Zp (l + 1))
    (hw : (ring (l + 1)).mul w w = (ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) (Eisen.three l))) (b : Nat) (hb : l + 1 + 1 = b * 8 + 1) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 5) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  have quot : ∀ (y t : Zp (l + 1)) (c d : Zp (l + 1)), (ring (l + 1)).mul y y = c → (ring (l + 1)).mul t t = d → (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) t = (ring (l + 1)).one →
      (ring (l + 1)).mul ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) = (ring (l + 1)).mul c ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) (Frobenius.pw (ring (l + 1)) t l)) :=
    fun y t c _ hy _ _ => quot5 l y t c hy
  match b, hb with
  | 0, hb0 => exact absurd (Nat.succ.inj hb0) (fun e => Nat.noConfusion e)
  | m + 1, hb =>
  have e : (m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0) + ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
  match two_8m1 m (by rw [e]; exact hPr) with
  | ⟨t0, ht0⟩ =>
    rw [e] at ht0
    have ht := rem_sq l t0 ht0
    have ht1 : mk (l + 1) t0 ≠ (ring (l + 1)).zero := fun e0 => by
      rw [e0, DetChain.mul_zero] at ht
      have h2 : Dv (l + 1 + 1) 2 := md_zero_dv (l + 1) 2 (congrArg Subtype.val ht.symm)
      match dv_le (l + 1 + 1) 1 h2 with
      | ⟨k, hk⟩ =>
        have h0 : l + k = 0 := Nat.succ.inj (Nat.succ.inj ((show l + k + 1 + 1 = l + 1 + 1 + k by lib_nat).trans hk))
        exact absurd (h0 ▸ Nat.le_trans hl2 (Nat.le_add_right l k)) (Nat.not_succ_le_zero 1)
    have hinv := ZMod.inv_exists l hq _ ht1
    have hz : (ring (l + 1)).mul ((ring (l + 1)).mul w (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l)) ((ring (l + 1)).mul w (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l)) = (ring (l + 1)).neg (Eisen.three l) := by
      rw [quot w (mk (l + 1) t0) _ _ hw ht hinv]
      rw [show (ring (l + 1)).mul ((ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) (Eisen.three l))) ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l) (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l))
          = (ring (l + 1)).neg ((ring (l + 1)).mul (Eisen.three l) ((ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l) (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l)) (mk (l + 1) 2))) by lib_ring,
        ← ht, show (ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l) (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l)) ((ring (l + 1)).mul (mk (l + 1) t0) (mk (l + 1) t0))
          = (ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l) (mk (l + 1) t0)) ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (mk (l + 1) t0) l) (mk (l + 1) t0)) by lib_ring, hinv]
      lib_ring
    match Eisen.inert_neg3 l hq hl2 _ hz with
    | ⟨c3, hc3⟩ =>
      have hl1 : l + 1 = (m + 1) * 8 := Nat.succ.inj hb
      match Inf7mod24.mod3 (m + 1) with
      | ⟨e3, r3, hr3, hr3l⟩ =>
        match r3, hr3l with
        | 0, _ => exact ⟨e3, 1, by rw [hb, hr3]; lib_nat, Or.inl rfl⟩
        | 1, _ =>
          exfalso
          exact Nat.noConfusion (Inf7mod24.uniq_rem3 (e3 * 8 + 2) c3 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
            (calc (e3 * 8 + 2) * 3 + 2 = (e3 * 3 + 1) * 8 := by lib_nat
              _ = (m + 1) * 8 := by rw [hr3]
              _ = l + 1 := hl1.symm
              _ = c3 * (1 + 2) := hc3
              _ = c3 * 3 + 0 := by lib_nat))
        | 2, _ =>
          exfalso
          exact Nat.noConfusion (Inf7mod24.uniq_rem3 (e3 * 8 + 5) c3 1 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.zero_lt_succ 2)
            (calc (e3 * 8 + 5) * 3 + 1 = (e3 * 3 + 2) * 8 := by lib_nat
              _ = (m + 1) * 8 := by rw [hr3]
              _ = l + 1 := hl1.symm
              _ = c3 * (1 + 2) := hc3
              _ = c3 * 3 + 0 := by lib_nat))
        | r3 + 3, hr3l => exact absurd hr3l (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 r3) h))

theorem cl_r5 (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (h3 : l + 1 + 1 ≠ 3) (hl2 : 2 ≤ l) (w : Zp (l + 1))
    (hw : (ring (l + 1)).mul w w = (ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) (Eisen.three l))) (b : Nat) (hb : l + 1 + 1 = b * 8 + 5) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 5) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  have quot : ∀ (y t : Zp (l + 1)) (c d : Zp (l + 1)), (ring (l + 1)).mul y y = c → (ring (l + 1)).mul t t = d → (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) t = (ring (l + 1)).one →
      (ring (l + 1)).mul ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) = (ring (l + 1)).mul c ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) (Frobenius.pw (ring (l + 1)) t l)) :=
    fun y t c _ hy _ _ => quot5 l y t c hy
  match Inf7mod24.mod3 b with
  | ⟨e3, r3, hr3, hr3l⟩ =>
    match r3, hr3l with
    | 0, _ => exact ⟨e3, 5, by rw [hb, hr3]; lib_nat, Or.inr rfl⟩
    | 2, _ =>
      exfalso
      have hq3 : Dv 3 (l + 1 + 1) := ⟨e3 * 8 + 7, by rw [hb, hr3]; lib_nat⟩
      cases hq 3 hq3 with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e => exact h3 e.symm
    | 1, _ =>
      exfalso
      match Eisen.split_neg3 l hq ⟨e3 * 8 + 4, by rw [Nat.succ.inj hb, hr3]; lib_nat⟩ with
      | ⟨z, hz⟩ =>
        have hz0 : z ≠ (ring (l + 1)).zero := fun e0 => by
          rw [e0, DetChain.mul_zero] at hz
          apply Eisen.three_ne_zero l hl2
          calc Eisen.three l = (ring (l + 1)).neg ((ring (l + 1)).neg (Eisen.three l)) := (DetChain.neg_neg' (ring (l + 1)) _).symm
            _ = (ring (l + 1)).neg (ring (l + 1)).zero := by rw [← hz]
            _ = (ring (l + 1)).zero := by lib_ring
        have hinv := ZMod.inv_exists l hq _ hz0
        have h2 : (ring (l + 1)).mul ((ring (l + 1)).mul w (Frobenius.pw (ring (l + 1)) z l)) ((ring (l + 1)).mul w (Frobenius.pw (ring (l + 1)) z l)) = mk (l + 1) 2 := by
          rw [quot w z _ _ hw hz hinv]
          rw [show (ring (l + 1)).mul ((ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) (Eisen.three l))) ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) z l) (Frobenius.pw (ring (l + 1)) z l))
              = (ring (l + 1)).mul (mk (l + 1) 2) ((ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) z l) (Frobenius.pw (ring (l + 1)) z l)) ((ring (l + 1)).neg (Eisen.three l))) by lib_ring,
            ← hz, show (ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) z l) (Frobenius.pw (ring (l + 1)) z l)) ((ring (l + 1)).mul z z)
              = (ring (l + 1)).mul ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) z l) z) ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) z l) z) by lib_ring, hinv]
          lib_ring
        have hsq := sq_rem l _ (show (ring (l + 1)).mul (mk (l + 1) ((ring (l + 1)).mul w (Frobenius.pw (ring (l + 1)) z l)).val) (mk (l + 1) ((ring (l + 1)).mul w (Frobenius.pw (ring (l + 1)) z l)).val) = mk (l + 1) 2 by rw [mk_val]; exact h2)
        exact two_8m5 (e3 * 3 + 1) (by rw [show (e3 * 3 + 1 + (e3 * 3 + 1) + 1) + ((e3 * 3 + 1 + (e3 * 3 + 1) + 1) + 0) + ((e3 * 3 + 1 + (e3 * 3 + 1) + 1) + ((e3 * 3 + 1 + (e3 * 3 + 1) + 1) + 0)) + 1 = l + 1 + 1 by rw [hb, hr3]; lib_nat]; exact hPr)
          ⟨_, by rw [show (e3 * 3 + 1 + (e3 * 3 + 1) + 1) + ((e3 * 3 + 1 + (e3 * 3 + 1) + 1) + 0) + ((e3 * 3 + 1 + (e3 * 3 + 1) + 1) + ((e3 * 3 + 1 + (e3 * 3 + 1) + 1) + 0)) + 1 = l + 1 + 1 by rw [hb, hr3]; lib_nat]; exact hsq⟩
    | r3 + 3, hr3l => exact absurd hr3l (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 r3) h))

/-- −1 = i0² and −6 = w² in 𝔽_q (q odd, q ≠ 3) ⟹ q ≡ 1 or 5 (mod 24). -/
theorem classify5 (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hodd : ∀ c, l + 1 + 1 = 2 * c → False)
    (h3 : l + 1 + 1 ≠ 3) (hl2 : 2 ≤ l) (i0 w : Zp (l + 1)) (hi : (ring (l + 1)).mul i0 i0 = (ring (l + 1)).neg (ring (l + 1)).one)
    (hw : (ring (l + 1)).mul w w = (ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) (Eisen.three l))) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 5) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  -- a square root y of c in 𝔽_q and a unit t with t² = d give (y/t)² = c/d
  have quot : ∀ (y t : Zp (l + 1)) (c d : Zp (l + 1)), (ring (l + 1)).mul y y = c → (ring (l + 1)).mul t t = d → (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) t = (ring (l + 1)).one →
      (ring (l + 1)).mul ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) ((ring (l + 1)).mul y (Frobenius.pw (ring (l + 1)) t l)) = (ring (l + 1)).mul c ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) t l) (Frobenius.pw (ring (l + 1)) t l)) :=
    fun y t c d hy _ _ => by rw [← hy]; lib_ring
  match Inf7mod8.mod8 (l + 1 + 1) with
  | ⟨b, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
    | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
    | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
    | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
    | 3, _ =>
      exfalso
      have hl : l = 2 * (2 * (2 * b)) + 1 := Nat.succ.inj (Nat.succ.inj (hb.trans (by lib_nat)))
      subst hl
      exact GaussSplit.inert_three_mod_four (2 * b) hq i0 hi
    | 7, _ =>
      exfalso
      have hl : l = 2 * (2 * (2 * b + 1)) + 1 := Nat.succ.inj (Nat.succ.inj (hb.trans (by lib_nat)))
      subst hl
      exact GaussSplit.inert_three_mod_four (2 * b + 1) hq i0 hi
    | 1, _ =>
      exact cl_r1 l hq hodd hl2 w hw b hb
    | 5, _ =>
      exact cl_r5 l hq h3 hl2 w hw b hb
    | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))

/-- prime factors of M = 2C² + 3 = A² + B² (M ≡ 5 mod 24, ≡ 5 mod 7) are ≡ 1 or 5 (mod 24). -/
theorem allowed5 (i a c7 l : Nat)
    (h24 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = a * 24 + 5)
    (h7 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = c7 * 7 + 5)
    (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3)) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 5) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  match Inf19mod24.odd_N l _ (a * 12 + 2) hq hdv (by rw [h24]; lib_nat) with
  | ⟨s, hs⟩ =>
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc =>
    odd_not_dv2 (s + 1) c (by rw [show 2 * (s + 1) + 1 = l + 1 + 1 by rw [hs]; lib_nat, hc]; lib_nat)
  have h3 : l + 1 + 1 ≠ 3 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ =>
      have := Inf7mod24.uniq_rem3 (a * 8 + 1) w 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
        (by rw [show (a * 8 + 1) * 3 + 2 = a * 24 + 5 by lib_nat, ← h24, hw]; lib_nat)
      exact Nat.noConfusion this
  have hl2 : 2 ≤ l := by
    match l, hs with
    | 0, hs0 => exact absurd hs0 (fun e => Nat.noConfusion e)
    | 1, _ => exact absurd rfl h3
    | l + 2, _ => exact Nat.le_add_left 2 l
  -- the two representations in 𝔽_q (M kept atomic)
  generalize hMd : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = M at hdv
  have hM0 : mk (l + 1) M = (ring (l + 1)).zero := Subtype.ext (dv_md_zero (l + 1) M hdv)
  have hM2 : mk (l + 1) (2 * M) = (ring (l + 1)).zero := Subtype.ext (dv_md_zero (l + 1) (2 * M) (dv_mul_left 2 _ _ hdv))
  have hAB : (ring (l + 1)).add ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) (mk (l + 1) (i * i + 6 * i + 7)))
      ((ring (l + 1)).mul (mk (l + 1) (i * i + 4 * i + 2)) (mk (l + 1) (i * i + 4 * i + 2))) = (ring (l + 1)).zero :=
    (show (ring (l + 1)).add ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) (mk (l + 1) (i * i + 6 * i + 7)))
        ((ring (l + 1)).mul (mk (l + 1) (i * i + 4 * i + 2)) (mk (l + 1) (i * i + 4 * i + 2)))
        = mk (l + 1) ((i * i + 6 * i + 7) * (i * i + 6 * i + 7) + (i * i + 4 * i + 2) * (i * i + 4 * i + 2)) by
      rw [TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add]).trans ((congrArg (mk (l + 1)) ((ab_id i).trans hMd)).trans hM0)
  have hW : (ring (l + 1)).add ((ring (l + 1)).mul (mk (l + 1) (2 * (i * i + 5 * i + 5))) (mk (l + 1) (2 * (i * i + 5 * i + 5)))) (mk (l + 1) 6) = (ring (l + 1)).zero :=
    (show (ring (l + 1)).add ((ring (l + 1)).mul (mk (l + 1) (2 * (i * i + 5 * i + 5))) (mk (l + 1) (2 * (i * i + 5 * i + 5)))) (mk (l + 1) 6)
        = mk (l + 1) (2 * (i * i + 5 * i + 5) * (2 * (i * i + 5 * i + 5)) + 6) by rw [TwoPower.mk_mul, PrimeOneModQ.mk_add]).trans
      ((congrArg (mk (l + 1)) (show 2 * (i * i + 5 * i + 5) * (2 * (i * i + 5 * i + 5)) + 6 = 2 * M by rw [← hMd]; generalize i * i + 5 * i + 5 = C; lib_nat)).trans hM2)
  have hw := DetChain.neg_unique (ring (l + 1)) _ _ hW
  generalize mk (l + 1) (2 * (i * i + 5 * i + 5)) = w at hw
  have h6 : mk (l + 1) 6 = (ring (l + 1)).mul (mk (l + 1) 2) (Eisen.three l) := by
    rw [← mk3, TwoPower.mk_mul]
  -- B is a unit
  have hB0 : mk (l + 1) (i * i + 4 * i + 2) ≠ (ring (l + 1)).zero := fun e => by
    rw [e, DetChain.mul_zero, DetChain.add_zero'] at hAB
    have hA0 := sq_zero l hq _ hAB
    have hqA : Dv (l + 1 + 1) (i * i + 6 * i + 7) := md_zero_dv (l + 1) _ (congrArg Subtype.val hA0)
    have hqB : Dv (l + 1 + 1) (i * i + 4 * i + 2) := md_zero_dv (l + 1) _ (congrArg Subtype.val e)
    have h25 : Dv (l + 1 + 1) (2 * i + 5) := dv_sub (l + 1) _ _ hqB (by rw [show i * i + 4 * i + 2 + (2 * i + 5) = i * i + 6 * i + 7 by lib_nat]; exact hqA)
    have h7' : Dv (l + 1 + 1) 7 := dv_sub (l + 1) _ 7 (dv_mul_left 4 _ _ hqB)
      (by rw [show 4 * (i * i + 4 * i + 2) + 7 = (2 * i + 3) * (2 * i + 5) by lib_nat]; exact dv_mul_left _ _ _ h25)
    have h5 : Dv (l + 1 + 1) 5 := dv_sub (l + 1) _ 5 (dv_mul_left c7 _ _ h7') (by rw [← h7, hMd]; exact hdv)
    have e5 := Inf11mod24.dv5 l h5
    rw [e5] at h7'
    match h7' with
    | ⟨w, hw⟩ =>
      exact Nat.noConfusion (Inf3mod8.uniq_rem 4 1 w 2 0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by show 1 * 5 + 2 = w * 5 + 0; rw [show 1 * 5 + 2 = 7 from rfl, hw]; lib_nat))
  have hv := ZMod.inv_exists l hq _ hB0
  generalize Frobenius.pw (ring (l + 1)) (mk (l + 1) (i * i + 4 * i + 2)) l = v at hv
  have hAA := DetChain.neg_unique (ring (l + 1)) _ _ hAB
  have hi : (ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) v) ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) v) = (ring (l + 1)).neg (ring (l + 1)).one := by
    rw [show (ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) v) ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) v)
        = (ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) (mk (l + 1) (i * i + 6 * i + 7))) ((ring (l + 1)).mul v v) by lib_ring, hAA,
      show (ring (l + 1)).mul ((ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) (i * i + 4 * i + 2)) (mk (l + 1) (i * i + 4 * i + 2)))) ((ring (l + 1)).mul v v)
        = (ring (l + 1)).neg ((ring (l + 1)).mul ((ring (l + 1)).mul v (mk (l + 1) (i * i + 4 * i + 2))) ((ring (l + 1)).mul v (mk (l + 1) (i * i + 4 * i + 2)))) by lib_ring, hv]
    lib_ring
  generalize (ring (l + 1)).mul (mk (l + 1) (i * i + 6 * i + 7)) v = i0 at hi
  rw [h6] at hw
  exact classify5 l hq hodd h3 hl2 i0 w hi hw

/-- (Ku + 9)² + 5(Ku + 9) + 5 = K(Ku² + 23u) + 131 (K an atom). -/
theorem c12_gen (K u : Nat) : (K * u + 9) * (K * u + 9) + 5 * (K * u + 9) + 5 = K * (K * u * u + 23 * u) + 131 := by lib_nat

/-- 2(Kt + 11)² + 3 = 2K(Kt² + 22t) + 245. -/
theorem m24_gen (K t : Nat) : 2 * (K * t + 11) * (K * t + 11) + 3 = (2 * K) * (K * t * t + 22 * t) + 245 := by lib_nat

/-- (Kv + 4)² + 5(Kv + 4) + 5 = K(Kv² + 13v) + 41. -/
theorem c7_gen (K v : Nat) : (K * v + 4) * (K * v + 4) + 5 * (K * v + 4) + 5 = K * (K * v * v + 13 * v) + 41 := by lib_nat

/-- 2(Kw + 6)² + 3 = K(2Kw² + 24w) + 75. -/
theorem m7_gen (K w : Nat) : 2 * (K * w + 6) * (K * w + 6) + 3 = K * (2 * K * w * w + 24 * w) + 75 := by lib_nat

theorem m5_gen (z : Nat) : 2 * ((5 * z) * (5 * z) + 5 * (5 * z) + 5) * ((5 * z) * (5 * z) + 5 * (5 * z) + 5) + 3
    = (10 * ((5 * z * z + 5 * z + 1) * (5 * z * z + 5 * z + 1))) * 5 + 3 := by
  rw [show (5 * z) * (5 * z) + 5 * (5 * z) + 5 = 5 * (5 * z * z + 5 * z + 1) by lib_nat]
  generalize 5 * z * z + 5 * z + 1 = W
  lib_nat

theorem cq_gen (i M5 r0 Q : Nat) (hk : i + 3 = 168 * (M5 * M5)) (hr : M5 = r0 * Q) :
    i * i + 5 * i + 5 + 1 = ((i + 2) * 168 * M5 * r0) * Q := by
  rw [show i * i + 5 * i + 5 + 1 = (i + 2) * (i + 3) by lib_nat, hk]
  have e : (i + 2) * (168 * (M5 * M5)) = (i + 2) * (168 * (r0 * Q * M5)) := congrArg (fun z => (i + 2) * (168 * (z * M5))) hr
  rw [e]; lib_nat

/-- q | C + 1, q | 2C² + 3 ⟹ q | 5. -/
theorem bound5 (C r w Q : Nat) (hC : C + 1 = r * (Q + 1 + 1)) (hM : 2 * C * C + 3 = w * (Q + 1 + 1)) : Dv (Q + 1 + 1) 5 := by
  have h1 : Dv (Q + 1 + 1) (2 * (C + 1) * (C + 1)) := ⟨2 * r * (C + 1), by
    have e : 2 * (C + 1) * (C + 1) = 2 * (r * (Q + 1 + 1)) * (C + 1) := congrArg (fun z => 2 * z * (C + 1)) hC
    rw [e]; lib_nat⟩
  have h2 : Dv (Q + 1 + 1) (2 * (C + 1) * (C + 1) + 5) := ⟨w + 4 * r, by
    rw [show 2 * (C + 1) * (C + 1) + 5 = (2 * C * C + 3) + 4 * (C + 1) by lib_nat, hM, hC]; lib_nat⟩
  exact dv_sub (Q + 1) _ 5 h1 h2

/-- the descent and the bound, with i, u, v, z, m abstract. -/
theorem main5 (B i u v z M5 : Nat) (hk : i + 3 = 168 * (M5 * M5))
    (hM5 : ∀ j r, j < B → 1 ≤ r → r ≤ 4 → Dv (5 * j + r) M5)
    (h24 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = ((12 * (12 * u * u + 23 * u + 10)) * (12 * u * u + 23 * u + 10) + 22 * (12 * u * u + 23 * u + 10) + 10) * 24 + 5)
    (h7 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = (2 * 7 * (7 * v * v + 13 * v + 5) * (7 * v * v + 13 * v + 5) + 24 * (7 * v * v + 13 * v + 5) + 10) * 7 + 5)
    (h5 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = (10 * ((5 * z * z + 5 * z + 1) * (5 * z * z + 5 * z + 1))) * 5 + 3) :
    ∃ c, (∀ d, Dv d (c * 24 + 5) → d = 1 ∨ d = c * 24 + 5) ∧ B < c * 24 + 5 := by
  match Inf17mod24.has_gen 3 (2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3) (Nat.le_of_ble_eq_true rfl)
      (fun l hq hdv => allowed5 i _ _ l h24 h7 hq hdv)
      _ _ (Nat.le_refl _) ⟨1, (Nat.one_mul _).symm⟩ ⟨_, h24⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqN⟩ =>
    have hq' : q = c * 24 + 5 := by rw [hc]
    refine ⟨c, by rw [← hq']; exact hq, ?_⟩
    rw [hq'] at hqN hq
    match c with
    | 0 =>
      exfalso
      match hqN with
      | ⟨w, hw⟩ =>
        exact Nat.noConfusion (Inf3mod8.uniq_rem 4 _ w 3 0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          (by show _ * 5 + 3 = w * 5 + 0; rw [← h5, hw]; lib_nat))
    | c + 1 =>
    cases Nat.lt_or_ge B ((c + 1) * 24 + 5) with
    | inl h => exact h
    | inr h =>
      exfalso
      match div_exists 4 ((c + 1) * 24 + 5) with
      | ⟨j, r, k, hj, hrk⟩ =>
        match r, hrk with
        | 0, _ =>
          cases hq 5 ⟨j, by rw [hj]; lib_nat⟩ with
          | inl e => exact Nat.noConfusion (Nat.succ.inj e)
          | inr e =>
            exact Nat.noConfusion (LibInt.nadd_right_cancel 5 ((show c * 24 + 23 + 1 + 5 = (c + 1) * 24 + 5 by lib_nat).trans e.symm |>.trans (show 5 = 0 + 5 from rfl)))
        | r + 1, hrk =>
          have hr4 : r + 1 ≤ 4 := Nat.le_of_succ_le_succ (show r + 1 + 1 ≤ 4 + 1 by rw [← hrk]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) (r + 1))
          have hjB : j < B := Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (by rw [hj, show j * 5 + (r + 1) = (j + 1) + (4 * j + r) by lib_nat]; exact Nat.le_add_right _ _)) h
          match hM5 j (r + 1) hjB (Nat.succ_le_succ (Nat.zero_le r)) hr4 with
          | ⟨r0, hr0⟩ =>
            have hr0' : M5 = r0 * ((c + 1) * 24 + 3 + 1 + 1) := by
              rw [hr0, show 5 * j + (r + 1) = (c + 1) * 24 + 3 + 1 + 1 by rw [show (c + 1) * 24 + 3 + 1 + 1 = (c + 1) * 24 + 5 from rfl, hj]; lib_nat]
            match hqN with
            | ⟨w, hw⟩ =>
              have h5' := bound5 _ _ w ((c + 1) * 24 + 3) (cq_gen i M5 r0 _ hk hr0') (hw.trans (by lib_nat))
              match dv_le _ 4 h5' with
              | ⟨k5, hk5⟩ =>
                exact Nat.noConfusion (LibInt.nadd_right_cancel 5
                  ((show c * 24 + k5 + 23 + 1 + 5 = (c + 1) * 24 + 3 + 1 + 1 + k5 by lib_nat).trans hk5))


/-- **Infinitely many primes p ≡ 5 (mod 24).** -/
theorem k_gen (K E : Nat) : 5 * (K * E) + K = K * (5 * E + 1) := by lib_nat

theorem u_gen (H : Nat) : 5 * (12 * H) + 165 = 12 * (5 * H + 13) + 9 := by lib_nat

theorem v_gen (J : Nat) : 5 * (7 * J) + 165 = 7 * (5 * J + 23) + 4 := by lib_nat

theorem inf_5mod24 (B : Nat) : ∃ c, (∀ d, Dv d (c * 24 + 5) → d = 1 ∨ d = c * 24 + 5) ∧ B < c * 24 + 5 := by
  match m5_sq B with
  | ⟨E, hE⟩ =>
  have hk : 5 * (168 * E) + 165 + 3 = 168 * (m5 B * m5 B) := by rw [hE]; exact k_gen 168 E
  have hH : 168 * E = 12 * (14 * E) := by lib_nat
  have hJ : 168 * E = 7 * (24 * E) := by lib_nat
  generalize 168 * E = G at hk hH hJ
  have hu : 5 * G + 165 = 12 * (5 * (14 * E) + 13) + 9 := by rw [hH]; exact u_gen _
  have hv7 : 5 * G + 165 = 7 * (5 * (24 * E) + 23) + 4 := by rw [hJ]; exact v_gen _
  have hz5 : 5 * G + 165 = 5 * (G + 33) := by lib_nat
  generalize 5 * G + 165 = i at hu hv7 hz5 hk
  generalize 5 * (14 * E) + 13 = u at hu
  generalize 5 * (24 * E) + 23 = v at hv7
  generalize G + 33 = z at hz5
  have hC12 : i * i + 5 * i + 5 = 12 * (12 * u * u + 23 * u + 10) + 11 := by
    rw [hu, c12_gen]; generalize 12 * u * u + 23 * u = A; lib_nat
  have h24 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = ((12 * (12 * u * u + 23 * u + 10)) * (12 * u * u + 23 * u + 10) + 22 * (12 * u * u + 23 * u + 10) + 10) * 24 + 5 := by
    rw [hC12, m24_gen]; generalize 12 * u * u + 23 * u + 10 = t; generalize 12 * t * t + 22 * t = A
    show 2 * 12 * A + 245 = (A + 10) * 24 + 5
    lib_nat
  have hC7 : i * i + 5 * i + 5 = 7 * (7 * v * v + 13 * v + 5) + 6 := by
    rw [hv7, c7_gen]; generalize 7 * v * v + 13 * v = A; lib_nat
  have h7 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = (2 * 7 * (7 * v * v + 13 * v + 5) * (7 * v * v + 13 * v + 5) + 24 * (7 * v * v + 13 * v + 5) + 10) * 7 + 5 := by
    rw [hC7, m7_gen]; generalize 7 * v * v + 13 * v + 5 = w; generalize 2 * 7 * w * w + 24 * w = A
    lib_nat
  have h5 : 2 * (i * i + 5 * i + 5) * (i * i + 5 * i + 5) + 3 = (10 * ((5 * z * z + 5 * z + 1) * (5 * z * z + 5 * z + 1))) * 5 + 3 := by
    rw [hz5]; exact m5_gen z
  exact main5 B i u v z (m5 B) hk (fun j r h1 h2 h3 => m5_dv B j r h1 h2 h3) h24 h7 h5

end Inf5mod24

#print axioms Inf5mod24.sq_zero
#print axioms Inf5mod24.mul5
#print axioms Inf5mod24.m5
#print axioms Inf5mod24.blk5
#print axioms Inf5mod24.m5_sq
#print axioms Inf5mod24.m5_dv
#print axioms Inf5mod24.mk3
#print axioms Inf5mod24.ab_id
#print axioms Inf5mod24.quot5
#print axioms Inf5mod24.cl_r1
#print axioms Inf5mod24.cl_r5
#print axioms Inf5mod24.classify5
#print axioms Inf5mod24.allowed5
#print axioms Inf5mod24.c12_gen
#print axioms Inf5mod24.m24_gen
#print axioms Inf5mod24.c7_gen
#print axioms Inf5mod24.m7_gen
#print axioms Inf5mod24.m5_gen
#print axioms Inf5mod24.cq_gen
#print axioms Inf5mod24.bound5
#print axioms Inf5mod24.main5
#print axioms Inf5mod24.k_gen
#print axioms Inf5mod24.u_gen
#print axioms Inf5mod24.v_gen
#print axioms Inf5mod24.inf_5mod24
