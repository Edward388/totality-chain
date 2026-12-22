/-
  lib/acc/AccSig3Exp.lean — T46 shared library, P vs NP cell 5' (combination C3 of work/PNP_MAG.md): the bound of
  AccSig3Bin.sig3_lb in terms of the encoding length m, with explicit constants. Parameters: u ≥ 5, K + 1 = 2^u blocks of
  r = 2u bits (w = u), index width W = 2u. Then
    m_val      m = 6 + 10·2^u + 26u + 88u·2^u + 32u² + 104u²·2^u   (exact encoding length)
    m_le       m ≤ 266·u²·2^u,  and 2^u ≤ m (so u ≤ log₂ m)
    sig3_exp   every ACC0 formula g deciding Sig3Lang on these instances, with 2·(nodes g + 1) + 5 ≤ 2^a, has
                 m² ≤ 266² · u³ · (4m + 6·a·leaves g)
  i.e. leaves g ≥ (m² / (266²·log₂³ m) − 4m) / (6a): Sigma_3-SAT needs m^(2−o(1)) leaves, with the o(1) explicit
  (a ≈ log₂ nodes).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Bin

namespace LibAccSig3Exp
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccNechProj LibAccCoEdCnf LibAccBinCnf LibAccBinLen
  LibAccSatLb LibAccSig3Bin

/-- the template read by the formula. -/
def tm (K u : Nat) : List (Bool ⊕ Nat) := cst (hdr (2 * u)) ++ tCnfB (2 * u) (tmplS K (u + u) ((K + 1) * (u + u)))

theorem len_tm (K u : Nat) : (tm K u).length =
    2 * u + 1 + (encCnfB (2 * u) (phi K (u + u) ++ unitX (fun _ => false) ((K + 1) * (u + u)))).length := by
  have h := congrArg List.length (encS_fill (fun _ => false) K (u + u) ((K + 1) * (u + u)) (2 * u))
  rw [fill, len_map, len_sig3] at h
  exact h.symm

/-- **Exact encoding length.** -/
theorem m_val (K u : Nat) : (tm K u).length =
    6 + 10 * (K + 1) + 26 * u + 88 * u * (K + 1) + 32 * u * u + 104 * u * u * (K + 1) := by
  rw [len_tm, len_enc, len_phi]
  generalize K + 1 = b
  lib_nat

theorem pos2 : ∀ y, 0 < 2 ^ y
  | 0 => by decide
  | y + 1 => Nat.mul_pos (pos2 y) (by decide)

/-- **Length bound.** -/
theorem m_le (K u : Nat) (hu : 1 ≤ u) : (tm K u).length ≤ 266 * u * u * (K + 1) := by
  rw [m_val]
  have hk : 1 ≤ K + 1 := Nat.succ_pos K
  have uu : 1 ≤ u * u := Nat.mul_le_mul hu hu
  have p1 : 1 ≤ u * u * (K + 1) := Nat.mul_le_mul uu hk
  have pK : K + 1 ≤ u * u * (K + 1) := by
    have := Nat.mul_le_mul_right (K + 1) uu; rw [Nat.one_mul] at this; exact this
  have pu : u ≤ u * u * (K + 1) := by
    have h1 : u ≤ u * u := by have := Nat.mul_le_mul_left u hu; rw [Nat.mul_one] at this; exact this
    have h2 := Nat.mul_le_mul h1 hk; rw [Nat.mul_one] at h2; exact h2
  have puK : u * (K + 1) ≤ u * u * (K + 1) := by
    have h1 : u ≤ u * u := by have := Nat.mul_le_mul_left u hu; rw [Nat.mul_one] at this; exact this
    exact Nat.mul_le_mul_right (K + 1) h1
  have puu : u * u ≤ u * u * (K + 1) := by
    have := Nat.mul_le_mul_left (u * u) hk; rw [Nat.mul_one] at this; exact this
  have e1 : 88 * u * (K + 1) = 88 * (u * (K + 1)) := by lib_nat
  have e2 : 32 * u * u = 32 * (u * u) := by lib_nat
  have e3 : 104 * u * u * (K + 1) = 104 * (u * u * (K + 1)) := by lib_nat
  have e4 : 266 * u * u * (K + 1) = 6 * (u * u * (K + 1)) + 10 * (u * u * (K + 1)) + 26 * (u * u * (K + 1)) +
      88 * (u * u * (K + 1)) + 32 * (u * u * (K + 1)) + 104 * (u * u * (K + 1)) := by
    have : 266 * u * u * (K + 1) = 266 * (u * u * (K + 1)) := by lib_nat
    rw [this]; generalize u * u * (K + 1) = P; lib_nat
  rw [e1, e2, e3, e4]
  generalize u * u * (K + 1) = P at p1 pK pu puK puu ⊢
  have c1 : 6 ≤ 6 * P := by have := Nat.mul_le_mul_left 6 p1; rw [Nat.mul_one] at this; exact this
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c1
    (Nat.mul_le_mul_left 10 pK)) (Nat.mul_le_mul_left 26 pu)) (Nat.mul_le_mul_left 88 puK))
    (Nat.mul_le_mul_left 32 puu)) (Nat.le_refl _)

theorem K_le_m (K u : Nat) : K + 1 ≤ (tm K u).length := by
  rw [m_val]
  refine Nat.le_trans (Nat.le_mul_of_pos_left (K + 1) (by decide : 0 < 10)) ?_
  refine Nat.le_trans (Nat.le_add_left _ 6) ?_
  generalize 10 * (K + 1) = c
  generalize 26 * u = d
  generalize 88 * u * (K + 1) = e
  generalize 32 * u * u = f
  generalize 104 * u * u * (K + 1) = g
  refine Nat.le.intro (k := d + e + f + g) ?_
  lib_nat

theorem lin_pow : ∀ v, 2 * (v + 5) + 7 ≤ 2 ^ (v + 5)
  | 0 => by decide
  | v + 1 => by
    have ih := lin_pow v
    have e1 : 2 * (v + 1 + 5) + 7 = (2 * (v + 5) + 7) + 2 := by lib_nat
    have e2 : 2 ^ (v + 1 + 5) = 2 ^ (v + 5) + 2 ^ (v + 5) := by
      show 2 ^ (v + 5) * 2 = _; lib_nat
    have h2 : 2 ≤ 2 ^ (v + 5) := Nat.le_trans (by decide : 2 ≤ 17) (Nat.le_trans (Nat.le_add_left 17 (2 * v)) (show 2 * v + 17 ≤ 2 ^ (v + 5) by
      have : 2 * (v + 5) + 7 = 2 * v + 17 := by lib_nat
      rw [← this]; exact ih))
    rw [e1, e2]
    exact Nat.add_le_add ih h2

theorem pow_pow2 (a : Nat) : ∀ e, (2 ^ a) ^ e = 2 ^ (a * e)
  | 0 => rfl
  | e + 1 => by
    show (2 ^ a) ^ e * 2 ^ a = 2 ^ (a * e + a)
    rw [pow_pow2 a e, pow_add']

theorem exp_le (x y : Nat) (h : 2 ^ x ≤ 2 ^ y) : x ≤ y :=
  match Nat.lt_or_ge y x with
  | .inr hy => hy
  | .inl hl => by
    match Nat.le.dest hl with
    | ⟨d, hd⟩ =>
      have h1 : 2 ^ (y + 1) ≤ 2 ^ x := by rw [← hd]; exact pow_mono 1 (y + 1) d
      have h2 : 2 ^ y < 2 ^ (y + 1) := by
        show 2 ^ y < 2 ^ y * 2
        have hp : 0 < 2 ^ y := pos2 y
        generalize 2 ^ y = q at hp ⊢
        refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) (Nat.le_of_eq ?_)
        lib_nat
      exact absurd (Nat.le_trans (Nat.lt_of_lt_of_le h2 h1) h) (Nat.lt_irrefl _)

/-- **Exponent form of sig3_lb** for u ≥ 5, K + 1 = 2^u. -/
theorem sig3_exp0 (u K a : Nat) (hu5 : 5 ≤ u) (hK1 : K + 1 = 2 ^ u) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (g : AF) (hg : ∀ y, evA y g = L (rdF y (tm K u).length))
    (ha : 2 * (ndA g + 1) + 5 ≤ 2 ^ a) :
    u * K * (K + 1) ≤ 2 * (K + 1) + a * (3 * blA (fun _ => true) g) := by
  have hu0 : 0 < u := Nat.lt_of_lt_of_le (by decide) hu5
  match Nat.le.dest hu5 with
  | ⟨v, hv⟩ =>
  have hlin : 2 * u + 7 ≤ 2 ^ u := by rw [← hv, Nat.add_comm 5 v]; exact lin_pow v
  have hK : 0 < K := by
    have h32 : 32 ≤ K + 1 := by
      rw [hK1, ← hv, Nat.add_comm 5 v, pow_add']
      exact Nat.le_trans (by decide : 32 ≤ 1 * 32) (Nat.mul_le_mul_right 32 (pos2 v))
    exact Nat.lt_of_lt_of_le (by decide : 0 < 31) (Nat.le_of_succ_le_succ h32)
  have hW : (K + 1) * (u + u) + 7 ≤ 2 ^ (2 * u) := by
    have e : 2 ^ (2 * u) = 2 ^ u * 2 ^ u := by rw [show 2 * u = u + u by lib_nat, pow_add']
    rw [e, ← hK1]
    have h1 : (K + 1) * (u + u) + 7 ≤ (K + 1) * (2 * u + 7) := by
      have : (K + 1) * (2 * u + 7) = (K + 1) * (u + u) + 7 * (K + 1) := by lib_nat
      rw [this]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 7 (Nat.succ_pos K)) _
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (K + 1) (hK1 ▸ hlin))
  have hb := sig3_lb K u u (2 * u) hu0 hK (Nat.le_of_eq hK1) hW L hL g hg
  have h1 : (2 * (ndA g + 1) + 5) ^ (3 * blA (fun _ => true) g) ≤ 2 ^ (a * (3 * blA (fun _ => true) g)) := by
    rw [← pow_pow2]; exact pow_le_base _ _ _ ha
  have h4 : 4 ^ (K + 1) = 2 ^ (2 * (K + 1)) := by rw [← pow_pow2]
  have h2 := Nat.le_trans hb (Nat.mul_le_mul (Nat.le_of_eq h4) h1)
  rw [← pow_add'] at h2
  exact exp_le _ _ h2

/-- **Explicit m^(2−o(1)) bound.** -/
theorem sig3_exp (u K a : Nat) (hu5 : 5 ≤ u) (hK1 : K + 1 = 2 ^ u) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (g : AF) (hg : ∀ y, evA y g = L (rdF y (tm K u).length))
    (ha : 2 * (ndA g + 1) + 5 ≤ 2 ^ a) :
    (tm K u).length * (tm K u).length ≤
      (266 * 266) * (u * u * u) * (4 * (tm K u).length + 6 * a * blA (fun _ => true) g) ∧ 2 ^ u ≤ (tm K u).length := by
  have hu1 : 1 ≤ u := Nat.le_trans (by decide) hu5
  have E := sig3_exp0 u K a hu5 hK1 L hL g hg ha
  have hK : 1 ≤ K := by
    match Nat.le.dest hu1 with
    | ⟨d, hd⟩ =>
      have h := pow_mono 1 1 d
      rw [hd, ← hK1] at h
      exact Nat.le_of_succ_le_succ h
  have hm := m_le K u hu1
  have hKm := K_le_m K u
  generalize (tm K u).length = m at hm hKm ⊢
  generalize blA (fun _ => true) g = l at E ⊢
  refine ⟨?_, hK1 ▸ hKm⟩
  have F : u * (K + 1) * (K + 1) ≤ 4 * (K + 1) + 6 * a * l := by
    have h2 : u * (K + 1) * (K + 1) ≤ 2 * (u * K * (K + 1)) := by
      have : 2 * (u * K * (K + 1)) = u * (K + K) * (K + 1) := by lib_nat
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u (Nat.add_le_add_left hK K))
    refine Nat.le_trans h2 (Nat.le_trans (Nat.mul_le_mul_left 2 E) (Nat.le_of_eq ?_))
    lib_nat
  have G : m * m ≤ (266 * 266) * (u * u * u) * (u * (K + 1) * (K + 1)) := by
    have : (266 * 266) * (u * u * u) * (u * (K + 1) * (K + 1)) = (266 * u * u * (K + 1)) * (266 * u * u * (K + 1)) := by
      generalize 266 = c; generalize K + 1 = b; lib_nat
    rw [this]; exact Nat.mul_le_mul hm hm
  refine Nat.le_trans G (Nat.mul_le_mul_left _ (Nat.le_trans F ?_))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hKm) _

end LibAccSig3Exp

#print axioms LibAccSig3Exp.len_tm
#print axioms LibAccSig3Exp.m_val
#print axioms LibAccSig3Exp.pos2
#print axioms LibAccSig3Exp.m_le
#print axioms LibAccSig3Exp.K_le_m
#print axioms LibAccSig3Exp.lin_pow
#print axioms LibAccSig3Exp.pow_pow2
#print axioms LibAccSig3Exp.exp_le
#print axioms LibAccSig3Exp.sig3_exp0
#print axioms LibAccSig3Exp.sig3_exp
