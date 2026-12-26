/-
  ym/FirstProd — T45, MK-start: the first product of the Wilson list at every coupling, with no hypothesis left.
  The reference of ym/LevelSq has the base Q², Q = a/(a+1), and the level 64 U.  Its slope is given up by the relative amount 1/c with
  c = 2^(19U) (ym/SlopeGive), which pays for the part of the Wilson list above the level (ym/FirstRowU):
    nat_scal    the comparison of the polynomial with 2^(29U)
    ref_hl      the reference is the heat list of base Q²
    row_ref     its row law (n+1) C_{n+1} ≤ (n+2) Q^(2n+3) C_n  (ym/UpperRat)
    first_prod  **for every T ≥ 1 there are Q₁ = (c a + 1)/(c (a+1)) < 1 and a level 64 V + 61 such that the product X X of the Wilson
                list X of β = 2t, t ≤ T, satisfies (n+1) (XX)_{n+1} ≤ (n+2) Q₁^(2n+3) (XX)_n on every row n up to that level**,
                uniformly in the truncation
  Lean 4 core only, no axioms.
-/
import ym.UpperRat
import ym.LevelSq
import ym.FirstRowU
import ym.SlopeGive
import ym.TwoSlopeSmall
import ym.HeatLR7

namespace FirstProd

open YMChain LinkIntegral SU2Char HeatPair MigdalCone MonoRef

/-! ## natural numbers -/

theorem mul_as (a b c : Nat) : a * b * c = a * (b * c) := by lib_nat
theorem ad_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by lib_nat

theorem le_pw : ∀ U : Nat, U ≤ 2 ^ U
  | 0 => Nat.zero_le _
  | U + 1 => by
    show U + 1 ≤ 2 ^ U * 2
    have h := Nat.add_le_add (le_pw U) (LevelPick.one_pw 2 (by decide) U)
    exact Nat.le_trans h (Nat.le_of_eq (by lib_nat))

theorem rearr (c A B C D U : Nat) : c * (A * U) * (B * U) * (C * U) * (D * U) = c * (U * (U * (U * U))) * (A * B * C * D) := by lib_nat

theorem pw29 (U : Nat) (hU : 6 ≤ U) : 2 ^ (19 * U) * (512 * U) * (1024 * U) * (128 * U) * (1024 * U) ≤ 2 ^ (29 * U) := by
  rw [rearr]
  have u := le_pw U
  have u4 := Nat.mul_le_mul u (Nat.mul_le_mul u (Nat.mul_le_mul u u))
  obtain ⟨e, he⟩ := ConcHalf.le_ex 36 (6 * U) (Nat.mul_le_mul (Nat.le_refl 6) hU)
  have s : 2 ^ (29 * U) = 2 ^ (19 * U) * (2 ^ U * (2 ^ U * (2 ^ U * 2 ^ U))) * (2 ^ 36 * 2 ^ e) := by
    rw [← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add,
      ← WilsonGoodAll.pw_add, ← he]
    exact congrArg (fun x => 2 ^ x) (by lib_nat)
  rw [s]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) u4) ?_
  have l : 512 * 1024 * 128 * 1024 ≤ 2 ^ 36 := by decide
  have m := Nat.mul_le_mul l (LevelPick.one_pw 2 (by decide) e)
  rw [Nat.mul_one] at m
  exact m

/-- the sizes of the reference against its level U = V + 1 -/
theorem sizes (T V : Nat) (hT : 1 ≤ T) (h : (8 * T * (4 * T + 1)) * (8 * T * (4 * T + 1)) ≤ 256 * V + 254) :
    5 ≤ V ∧ T * T ≤ V + 1 ∧ 2 * T * (2 * T) + 2 * (2 * T + 1) ≤ 8 * T * (4 * T + 1) := by
  have TT : 1 ≤ T * T := Nat.mul_le_mul hT hT
  have hg : 40 ≤ 8 * T * (4 * T + 1) :=
    Nat.le_trans (show 40 ≤ 8 * 1 * (4 * 1 + 1) by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) hT) (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 4) hT)))
  have g32 : 32 * (T * T) ≤ 8 * T * (4 * T + 1) := by
    rw [show 8 * T * (4 * T + 1) = 32 * (T * T) + 8 * T by lib_nat]
    exact Nat.le_add_right _ _
  refine ⟨?_, ?_, ?_⟩
  · cases Nat.lt_or_ge V 5 with
    | inr g => exact g
    | inl g =>
      have a := Nat.mul_le_mul hg hg
      have b : 256 * V + 254 ≤ 256 * 4 + 254 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 256) (Nat.le_of_lt_succ g)) 254
      exact absurd (Nat.le_trans a (Nat.le_trans h b)) (by decide)
  · cases Nat.lt_or_ge (V + 1) (T * T) with
    | inr g => exact g
    | inl g =>
      have a : 256 * (V + 1 + 1) ≤ 256 * (T * T) := Nat.mul_le_mul (Nat.le_refl 256) g
      have b := Nat.mul_le_mul g32 (Nat.le_trans (show 8 ≤ 40 by decide) hg)
      have c : 256 * (T * T) = 32 * (T * T) * 8 := by
        generalize T * T = x
        exact (Nat.mul_comm 256 x).trans ((show x * 256 = x * (32 * 8) from rfl).trans (by lib_nat))
      rw [← c] at b
      have d := Nat.le_trans a (Nat.le_trans b h)
      have e : 256 * V + 254 < 256 * (V + 1 + 1) := Nat.add_le_add_left (show 255 ≤ 256 + 256 by decide) (256 * V)
      exact absurd (Nat.lt_of_lt_of_le e d) (Nat.lt_irrefl _)
  · have a : T ≤ T * T := by
      have z := Nat.mul_le_mul (Nat.le_refl T) hT
      rw [Nat.mul_one] at z
      exact z
    have b : 2 ≤ 2 * (T * T) := Nat.mul_le_mul (Nat.le_refl 2) TT
    have c := Nat.add_le_add_left b (4 * (T * T) + 4 * T)
    refine Nat.le_trans (Nat.le_of_eq (show 2 * T * (2 * T) + 2 * (2 * T + 1) = 4 * (T * T) + 4 * T + 2 by lib_nat)) (Nat.le_trans c ?_)
    rw [show 8 * T * (4 * T + 1) = 4 * (T * T) + 4 * T + 2 * (T * T) + (26 * (T * T) + 4 * T) by lib_nat]
    exact Nat.le_add_right _ _

/-- **the polynomial against 2^(29U)** -/
theorem nat_scal (g k a V : Nat) (h : g * g ≤ 256 * V + 254) (ha : a + 1 = 2 * (g * g)) (hg : 1 ≤ g) (hk : k ≤ g) (hV : 5 ≤ V) :
    (2 ^ (19 * (V + 1)) * a + 1) * (2 * k * 2) * (32 * (V + 1) + 32 * (V + 1) + 1) * (4 * g) ≤ 2 ^ (29 * (V + 1)) := by
  have gU : g * g ≤ 256 * (V + 1) := Nat.le_trans h (Nat.add_le_add_left (show 254 ≤ 256 by decide) (256 * V))
  have g1 : g ≤ 256 * (V + 1) := by
    refine Nat.le_trans ?_ gU
    have z := Nat.mul_le_mul (Nat.le_refl g) hg
    rw [Nat.mul_one] at z
    exact z
  refine Nat.le_trans ?_ (pw29 (V + 1) (Nat.succ_le_succ hV))
  have c1 := LevelPick.one_pw 2 (by decide) (19 * (V + 1))
  generalize 2 ^ (19 * (V + 1)) = c at c1 ⊢
  generalize V + 1 = U at gU g1 ⊢
  have p1 : c * a + 1 ≤ c * (512 * U) := by
    refine Nat.le_trans (Nat.add_le_add_left c1 _) ?_
    show c * a + c ≤ _
    refine Nat.le_trans (Nat.le_of_eq (show c * a + c = c * (a + 1) from rfl)) (Nat.mul_le_mul (Nat.le_refl c) ?_)
    rw [ha]
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) gU) (Nat.le_of_eq ?_)
    exact (mul_as 2 256 U).symm
  have p2 : 2 * k * 2 ≤ 1024 * U := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_trans hk g1)) (Nat.le_refl 2)) (Nat.le_of_eq ?_)
    rw [show 2 * (256 * U) * 2 = 2 * 2 * (256 * U) by generalize 256 * U = x; lib_nat]
    exact (mul_as 4 256 U).symm
  have p4 : 4 * g ≤ 1024 * U :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) g1) (Nat.le_of_eq (mul_as 4 256 U).symm)
  have U1 : 1 ≤ U := by
    cases U with
    | zero => exact absurd (Nat.le_trans hg g1) (by decide)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le _)
  have p3 : 32 * U + 32 * U + 1 ≤ 128 * U := by
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul (show 1 ≤ 64 by decide) U1) (32 * U + 32 * U)) ?_
    refine Nat.le_of_eq ?_
    rw [← ad_mul, ← ad_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul p1 p2) p3) p4

/-- every row up to 64 U is a sum of two rows up to 32 U -/
theorem split2 (H n : Nat) (h : n ≤ H + H) : ∃ a b, a ≤ H ∧ b ≤ H ∧ a + b = n := by
  cases Nat.le_total n H with
  | inl g => exact ⟨n, 0, g, Nat.zero_le _, rfl⟩
  | inr g =>
    obtain ⟨c, hc⟩ := ConcHalf.le_ex H n g
    refine ⟨H, c, Nat.le_refl _, ?_, hc.symm⟩
    rw [hc] at h
    exact LevelPick.pos_add_le H c H h

/-! ## the reference -/

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem pos_pwR (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : R) (ha : YMChain.Pos K O a) : ∀ n, YMChain.Pos K O (pwR K a n)
  | 0 => ⟨h1, h10⟩
  | n + 1 => B2Box.pos_mul K O _ _ (pos_pwR h1 h10 a ha n) ha

theorem us_pw (Q : R) : ∀ k, us K (rs K (HeatCut.r0 K (K.mul Q Q)) (fun _ => K.mul (K.mul Q Q) (K.mul Q Q))) k = pwR K (K.mul Q Q) (k * (k + 2))
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | k + 1 => by
    show K.mul (rs K (HeatCut.r0 K (K.mul Q Q)) (fun _ => K.mul (K.mul Q Q) (K.mul Q Q)) k) (us K _ k) = _
    rw [HeatCut.rs_pw K (K.mul Q Q) k, us_pw Q k, show (k + 1) * (k + 1 + 2) = k + k + 3 + k * (k + 2) by lib_nat,
      GKS.pwR_add K _ (k + k + 3) (k * (k + 2))]

/-- the reference is the heat list -/
theorem ref_hl (Q : R) (N : Nat) :
    refL K (HeatCut.r0 K (K.mul Q Q)) (fun _ => K.mul (K.mul Q Q) (K.mul Q Q)) N = HeatR.hl K Q (N + 3) := by
  unfold refL HeatR.hl
  apply HeatLadder.listF_ext
  intro k
  show K.mul (cN K (k + 1)) _ = K.mul (cN K (k + 1)) (pwR K (K.mul Q Q) (k * (k + 2)))
  rw [us_pw K Q k]

include F in
/-- **the row law of the reference** -/
theorem row_ref (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (a b : Nat) (ha : 1 ≤ a) (hab : a < b)
    (hq : K.mul Q (cN K b) = cN K a) (hQ : YMChain.Pos K O Q) (n L : Nat) :
    O.le (K.mul (cN K (n + 1)) (cgc K (HeatR.hl K Q L) (HeatR.hl K Q L) (n + 1)))
      (K.mul (K.mul (cN K (n + 2)) (pwR K Q (2 * n + 2 + 1))) (cgc K (HeatR.hl K Q L) (HeatR.hl K Q L) n)) := by
  have h : O.le (K.mul (SecondRingC1.C K (SecondRingC1.hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))))
      (K.mul (SecondRingC1.C K (SecondRingC1.hH K Q) L n) (K.mul (cN K (n + 2)) (pwR K Q ((n + 1) * (n + 3))))) :=
    UpperRat.upper_rat K O F h1 h10 Q a b ha hab hq n L
  rw [HeatLR7.c_eq, HeatLR7.c_eq]
  rw [show (n + 1) * (n + 3) = n * (n + 2) + (2 * n + 2 + 1) by lib_nat, GKS.pwR_add] at h
  have pp := pos_pwR K O h1 h10 Q hQ (n * (n + 2))
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pp
  exact O.le_trans _ _ _ (UVRec.to_sub K O _ _ h) (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- the products of the reference are positive on the rows used -/
theorem ref_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (N n : Nat) (hn : n ≤ N) :
    YMChain.Pos K O (cgc K (HeatR.hl K Q (N + 3)) (HeatR.hl K Q (N + 3)) n) := by
  have h : O.le (pwR K Q (2 * (n * (n + 2)))) (cgc K (HeatR.hl K Q (N + 3)) (HeatR.hl K Q (N + 3)) n) :=
    TwoSlopeSmall.hc_low K O h1 Q Q hQ.1 (TripleE.le_of_eq' K O _ _ rfl) hQ1 N n hn
  have pp := pos_pwR K O h1 h10 Q hQ (2 * (n * (n + 2)))
  exact ⟨O.le_trans _ _ _ pp.1 h, fun e => pp.2 (O.le_antisymm _ _ (e ▸ h) pp.1)⟩

/-- the numerical hypothesis of ym/FirstRowU.row_U from its integer form -/
theorem scal_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (μ p : R) (hμ : O.le K.zero μ) (hp : O.le K.zero p) (d X G Z n Y2 : Nat)
    (hd : 1 ≤ d) (em : K.mul μ (cN K d) = K.one) (hG : O.le K.one (K.mul (cN K G) p)) (hN : (d + 1) * X * Y2 * G ≤ Z) :
    O.le (K.mul (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (cN K X)) (cN K Y2)) (K.mul (K.mul μ (K.mul (cN K (n + 2)) p)) (cN K Z)) := by
  have pd := SU2CharExp.pos_of_ge_one K O h1 h10 d hd
  have nn := fun k => B2Box.cN_nn K O h1 k
  have hN' := SU2CharExp.cN_mono K O h1 _ _ hN
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul] at hN'
  have e1 : cN K (d + 1) = K.add K.one (cN K d) := rfl
  have e2 : cN K (n + 2) = K.add K.one (cN K (n + 1)) := rfl
  have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn (n + 2)) hp) (UVRec.to_sub K O _ _ hN')
  have pr := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn (d + 1)) (nn X)) (nn Y2)
  have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn (n + 2)) pr) (UVRec.to_sub K O _ _ hG)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pd
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) pr) (TripleE.le_of_eq' K O _ _ ?_)
  rw [e1, e2]
  generalize cN K d = D at em ⊢
  generalize cN K X = x
  generalize cN K Y2 = y
  generalize cN K G = g
  generalize cN K Z = z
  generalize cN K (n + 1) = m
  have s : K.mul D (K.add (K.mul (K.mul μ (K.mul (K.add K.one m) p)) z) (K.neg (K.mul (K.mul (K.mul (K.add K.one μ) m) x) y)))
      = K.add (K.mul (K.mul (K.mul μ D) (K.mul (K.add K.one m) p)) z) (K.neg (K.mul (K.mul (K.mul (K.add D (K.mul μ D)) m) x) y)) := by lib_ring
  rw [s, em]
  lib_ring

/-- **the first product of the Wilson list** -/
theorem first_prod (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (T : Nat) (hT : 1 ≤ T) : ∃ (Q1 : R) (a V : Nat),
    a + 1 = 2 * ((8 * T * (4 * T + 1)) * (8 * T * (4 * T + 1))) ∧
    (8 * T * (4 * T + 1)) * (8 * T * (4 * T + 1)) ≤ 256 * V + 254 ∧
    K.mul Q1 (cN K (2 ^ (19 * (V + 1)) * (a + 1))) = cN K (2 ^ (19 * (V + 1)) * a + 1) ∧
    ∀ (t : R) (K' d n : Nat), O.le K.zero t → t ≠ K.zero → O.le t (cN K T) → 8 * (T * T) + 1 ≤ K' → n ≤ 64 * V + 61 →
      O.le (K.mul (cN K (n + 1)) (cgc K (WilsonCone.wl K O F t (K' + 1) (64 * V + 62 + 1 + d + 1))
          (WilsonCone.wl K O F t (K' + 1) (64 * V + 62 + 1 + d + 1)) (n + 1)))
        (K.mul (K.mul (cN K (n + 2)) (pwR K Q1 (2 * n + 2 + 1))) (cgc K (WilsonCone.wl K O F t (K' + 1) (64 * V + 62 + 1 + d + 1))
          (WilsonCone.wl K O F t (K' + 1) (64 * V + 62 + 1 + d + 1)) n)) := by
  obtain ⟨Q, a, V, ha, hq, hQ, hd, hs, good, all, below⟩ := LevelSq.ref_sq K O F h1 h10 T hT
  obtain ⟨V5, TU, kg⟩ := sizes T V hT hs
  have g1 : 1 ≤ 8 * T * (4 * T + 1) := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 8 by decide) hT) (Nat.succ_le_succ (Nat.zero_le _))
  have a1 : 1 ≤ a := by
    have z := Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul g1 g1)
    rw [← ha] at z
    exact Nat.le_of_succ_le_succ z
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have c1 := LevelPick.one_pw 2 (by decide) (19 * (V + 1))
  have num := nat_scal _ _ a V hs ha g1 kg V5
  refine ⟨K.mul (K.add K.one (F.inv (cN K (2 ^ (19 * (V + 1)) * a)))) Q, a, V, ha, hs, ?_⟩
  generalize 2 ^ (19 * (V + 1)) = c at c1 num ⊢
  have ca : 1 ≤ c * a := Nat.mul_le_mul c1 a1
  have pc := SU2CharExp.pos_of_ge_one K O h1 h10 _ ca
  have em : K.mul (F.inv (cN K (c * a))) (cN K (c * a)) = K.one := by
    rw [K.mul_comm]
    exact F.mul_inv _ pc.2
  have hμ := F.inv_pos _ pc.1 pc.2
  generalize F.inv (cN K (c * a)) = μ at em hμ ⊢
  refine ⟨?_, ?_⟩
  · have e : cN K (c * a + 1) = K.add (cN K (c * a)) K.one := by rw [cN_add, SU2CharExp.cN_one]
    rw [e, SU2CharExp.cN_mul K c (a + 1), show K.mul (K.mul (K.add K.one μ) Q) (K.mul (cN K c) (cN K (a + 1)))
      = K.mul (K.mul (K.add K.one μ) (cN K c)) (K.mul Q (cN K (a + 1))) by lib_ring, hq]
    rw [show K.mul (K.mul (K.add K.one μ) (cN K c)) (cN K a) = K.mul (K.add K.one μ) (K.mul (cN K c) (cN K a)) by lib_ring,
      ← SU2CharExp.cN_mul K c a]
    rw [show K.mul (K.add K.one μ) (cN K (c * a)) = K.add (cN K (c * a)) (K.mul μ (cN K (c * a))) by lib_ring, em]
  · intro t K' d n ht0 htne ht hK hn
    have bel := below t K' ht0 htne ht hK
    rw [ref_hl K Q (64 * V + 61)] at good bel
    have hH : 64 * V + 62 + 2 = 32 * (V + 1) + 32 * (V + 1) := by
      show 64 * (V + 1) = _
      rw [← ad_mul]
    have nH : n ≤ 32 * (V + 1) + 32 * (V + 1) := by
      rw [← hH]
      exact Nat.le_trans hn (Nat.le_add_right (64 * V + 61) 3)
    obtain ⟨i, j, hi, hj, hij⟩ := split2 (32 * (V + 1)) n nH
    have pB := ref_pos K O h1 h10 Q hQ hQ1 (64 * V + 61) n hn
    have row := row_ref K O F h1 h10 Q a (a + 1) a1 (Nat.lt_succ_self a) hq hQ n (64 * V + 61 + 3)
    have gain := SlopeGive.row_give K O h1 Q (K.mul (K.add K.one μ) Q) μ hQ.1 hμ (TripleE.le_of_eq' K O _ _ rfl) (2 * n + 2) _ _ _ _
      (B2Box.cN_nn K O h1 (n + 2)) pB.1 row
    have m1 : O.le Q (K.mul (K.add K.one μ) Q) := UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hμ hQ.1) (by lib_ring)
    have q0 : O.le K.zero (K.mul (K.add K.one μ) Q) := O.le_trans _ _ _ hQ.1 m1
    have big : O.le K.one (K.mul (cN K (4 * (8 * T * (4 * T + 1)))) (pwR K (K.mul (K.add K.one μ) Q) (2 * n + 2 + 1))) := by
      have A := all (32 * V + 31) (by
        show 32 * V + 32 ≤ 64 * V + 63
        exact Nat.add_le_add (Nat.mul_le_mul (show 32 ≤ 64 by decide) (Nat.le_refl V)) (show 32 ≤ 63 by decide))
      rw [HeatLR7.pw_sq] at A
      have le : 2 * n + 2 + 1 ≤ 32 * V + 31 + (32 * V + 31) + 3 + (32 * V + 31 + (32 * V + 31) + 3) := by
        have z := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) hn) 3
        refine Nat.le_trans z ?_
        have e : 32 * V + 31 + (32 * V + 31) + 3 = 64 * V + 65 := by
          rw [show 64 * V = 32 * V + 32 * V from ad_mul 32 32 V]
          generalize 32 * V = x
          show x + 31 + (x + 31) + 3 = x + x + 65
          exact congrArg (fun y => y + 34) ((Nat.add_right_comm x 31 x))
        rw [e]
        generalize 64 * V = x
        have e2 : 2 * (x + 61) + 3 = x + x + 125 := by
          rw [Nat.two_mul]
          exact congrArg (fun y => y + 64) (Nat.add_right_comm x 61 x)
        have e3 : x + 65 + (x + 65) = x + x + 130 := congrArg (fun y => y + 65) (Nat.add_right_comm x 65 x)
        rw [e2, e3]
        exact Nat.add_le_add_left (show 125 ≤ 130 by decide) (x + x)
      obtain ⟨r, hr⟩ := ConcHalf.le_ex _ _ le
      have an := FlowAll.pw_anti K O h1 Q hQ.1 hQ1 (2 * n + 2 + 1) r
      rw [← hr] at an
      have gn := B2Box.cN_nn K O h1 (4 * (8 * T * (4 * T + 1)))
      have up := TuranAll.pw_mono K O h1 Q _ hQ.1 m1 (2 * n + 2 + 1)
      exact O.le_trans _ _ _ A (N0CellC.mul_le_l K O _ _ _ gn (O.le_trans _ _ _ an up))
    have pq := AreaLower.pw_nn K O (K.mul (K.add K.one μ) Q) q0 h1 (2 * n + 2 + 1)
    have sc := scal_of K O h1 h10 μ _ hμ pq (c * a) (2 * (2 * T * (2 * T) + 2 * (2 * T + 1)) * 2) _ _ n _ ca em big num
    rw [SU2CharExp.cN_mul K (2 * (2 * T * (2 * T) + 2 * (2 * T + 1))) 2, SU2CharExp.cN_mul K 2] at sc
    rw [← hij] at gain pB sc pq ⊢
    exact FirstRowU.row_U K O F h1 h10 t ht0 htne T hT ht K' (64 * V + 62) d (V + 1) hK TU hH (HeatR.hl K Q (64 * V + 61 + 3))
      (HeatR.len_hl K Q _) good bel i j hi hj μ _ _ hμ (B2Box.cN_nn K O h1 _)
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) pq) pB gain sc

end FirstProd

#print axioms FirstProd.nat_scal
#print axioms FirstProd.ref_hl
#print axioms FirstProd.row_ref
#print axioms FirstProd.scal_of
#print axioms FirstProd.first_prod
