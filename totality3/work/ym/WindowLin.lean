/-
  ym/WindowLin — T45, MK-start: the theta window of the heat recursion opens at a box linear in 1/(1−Q).
  ym/VThUni.wd_uni finds the box from the Archimedean property, so its size is not known.  Here it is explicit and pointwise in Q:
    gauss_tail   L (1−Q) ≥ 2^(a+16) and A ≤ 2^a give A · 256 (L+1)⁴ Q^(L²) ≤ (1−Q)⁴: the Gaussian beats every such polynomial, since
                 2^K Q^L ≤ 1 can be raised to the power L
    th3_at       3 ≤ ϑ₃(y)² (1−y²) from the box 4 (2+n) on, 25 n (1−y) ≥ 4
    th_at        the three theta bounds from the box 4 (2+n) on, n (1−Q) ≥ 2³²
    wd_at        **the window facts Wd for every r' ≥ 4 (2+n), n (1−Q) ≥ 2³²**
  No Archimedean hypothesis.  Lean 4 core only, no axioms.
-/
import ym.VThUni
import ym.UpperRat
import ym.FirstProd

namespace WindowLin

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VTh3Lo VThEv VThUni

/-! ## natural numbers -/

theorem self_pw (b L : Nat) (hb : 1 ≤ b) (hL : 1 ≤ L) : b ≤ b ^ L := by
  cases L with
  | zero => exact absurd hL (by decide)
  | succ L =>
    show b ≤ b ^ L * b
    have a := Nat.mul_le_mul (LevelPick.one_pw b hb L) (Nat.le_refl b)
    rw [Nat.one_mul] at a
    exact a

theorem succ_pw : ∀ L : Nat, L + 1 ≤ 2 ^ L
  | 0 => Nat.le_refl _
  | L + 1 => by
    show L + 1 + 1 ≤ 2 ^ L * 2
    have h := Nat.mul_le_mul (succ_pw L) (Nat.le_refl 2)
    refine Nat.le_trans ?_ h
    rw [show (L + 1) * 2 = L + 1 + 1 + L by lib_nat]
    exact Nat.le_add_right _ _

theorem q4 (x u : Nat) (h : x ≤ u) : x * x * (x * x) ≤ u * u * (u * u) :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul h h)

theorem u16 (L : Nat) : 2 ^ L * 2 ^ L * (2 ^ L * 2 ^ L) = 16 ^ L := by
  rw [FirstRowU.mul_pw, FirstRowU.mul_pw]

theorem nat_gauss (a L A : Nat) (hA : A ≤ 2 ^ a) (hL : 1 ≤ L) :
    A * (256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1)))) * (L * L * (L * L)) ≤ (2 ^ (a + 16)) ^ L := by
  have e : (2 ^ (a + 16)) ^ L = (2 ^ a) ^ L * (256 ^ L * 16 ^ L) * 16 ^ L := by
    rw [FirstRowU.mul_pw, FirstRowU.mul_pw, FirstRowU.mul_pw, WilsonGoodAll.pw_add]
    exact congrArg (fun x => x ^ L) (FirstProd.mul_as (2 ^ a) (256 * 16) 16).symm
  rw [e]
  have s := q4 _ _ (succ_pw L)
  rw [u16] at s
  have s' := q4 _ _ (Nat.le_trans (Nat.le_succ L) (succ_pw L))
  rw [u16] at s'
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans hA (self_pw _ L (LevelPick.one_pw 2 (by decide) a) hL))
    (Nat.mul_le_mul (self_pw 256 L (by decide) hL) s)) s'

theorem to_n (n N : Nat) (h : 4 * (2 + n) ≤ N) : n ≤ N := by
  refine Nat.le_trans ?_ h
  rw [show 4 * (2 + n) = n + (3 * n + 8) by lib_nat]
  exact Nat.le_add_right _ _

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_pw (Q : R) (a : Nat) : ∀ n, pwR K (pwR K Q a) n = pwR K Q (a * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pwR K (pwR K Q a) n) (pwR K Q a) = pwR K Q (a * n + a)
    rw [pw_pw Q a n, GKS.pwR_add]

theorem pw4 (x : R) : pwR K x 4 = K.mul (K.mul x x) (K.mul x x) := by
  show K.mul (K.mul (K.mul (K.mul K.one x) x) x) x = _
  lib_ring

theorem one_sq (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) : O.le (K.add K.one (K.neg Q)) (K.add K.one (K.neg (K.mul Q Q))) :=
  UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hQ (UVRec.to_sub K O _ _ hQ1)) (by lib_ring)

theorem grow (h1 : O.le K.zero K.one) (Q : R) (hQ1 : O.le Q K.one) (c : R) (n N : Nat) (h : n ≤ N)
    (hK : O.le c (K.mul (cN K n) (K.add K.one (K.neg Q)))) : O.le c (K.mul (cN K N) (K.add K.one (K.neg Q))) :=
  O.le_trans _ _ _ hK (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ h) (UVRec.to_sub K O _ _ hQ1))

theorem div_in (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (c : Nat) (hc : 1 ≤ c) (X Y : R)
    (h : O.le (K.mul (cN K c) X) Y) : O.le X (K.mul (F.inv (cN K c)) Y) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 c hc
  have e := F.mul_inv _ p.2
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ p
  refine O.le_trans _ _ _ (UVRec.to_sub K O _ _ h) (R2aAbs.leq K O _ _ ?_)
  generalize F.inv (cN K c) = i at e ⊢
  generalize cN K c = d at e ⊢
  rw [show K.mul d (K.add (K.mul i Y) (K.neg X)) = K.add (K.mul (K.mul d i) Y) (K.neg (K.mul d X)) by lib_ring, e, K.one_mul]

/-- **the Gaussian against a polynomial** -/
theorem gauss_tail (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (a L A : Nat)
    (hA : A ≤ 2 ^ a) (hK : O.le (cN K (2 ^ (a + 16))) (K.mul (cN K L) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (cN K A) (K.mul (cN K (256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1))))) (pwR K Q (L * L)))) (pwR K (K.add K.one (K.neg Q)) 4) := by
  have p2 := SU2CharExp.pos_of_ge_one K O h1 h10 _ (LevelPick.one_pw 2 (by decide) (a + 16))
  have o2 : O.le K.one (cN K (2 ^ (a + 16))) := by
    have z := GaussMom.cN_mono K O h1 _ _ (LevelPick.one_pw 2 (by decide) (a + 16))
    rw [SU2CharExp.cN_one] at z
    exact z
  have hL : 1 ≤ L := by
    cases L with
    | zero =>
      refine absurd (O.le_antisymm _ _ (O.le_trans _ _ _ hK (R2aAbs.leq K O _ _ ?_)) p2.1) p2.2
      show K.mul K.zero _ = K.zero
      lib_ring
    | succ L => exact Nat.succ_le_succ (Nat.zero_le _)
  have pq := ThetaDup5.pw_nn K O Q hQ h1
  have g := VTailEv.geo K O h1 Q hQ hQ1 L
  -- 2^K Q^L ≤ 1
  have z1 : O.le (K.mul (cN K (2 ^ (a + 16))) (pwR K Q L)) K.one := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ g) (pq L))
      (O.mul_nonneg _ _ (pq L) (UVRec.to_sub K O _ _ hK))) ?_
    generalize pwR K Q L = x
    generalize cN K (2 ^ (a + 16)) = y
    generalize cN K L = z
    lib_ring
  have z2 := Tail.pw_le_one K O h1 _ (O.mul_nonneg _ _ p2.1 (pq L)) z1 L
  rw [GKS2.pwR_mul, pw_pw, ← UpperRat.pw_c] at z2
  have n1 := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (nat_gauss a L A hA hL)) (pq (L * L))
  -- 1 ≤ (L (1−Q))⁴
  have v := TuranAll.pw_mono K O h1 K.one _ h1 (O.le_trans _ _ _ o2 hK) 4
  rw [LinkIntegral.pw_one' K, pw4] at v
  have l4 := SU2CharExp.pos_of_ge_one K O h1 h10 (L * L * (L * L)) (Nat.mul_le_mul (Nat.mul_le_mul hL hL) (Nat.mul_le_mul hL hL))
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ l4
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ n1) (UVRec.to_sub K O _ _ z2)) (UVRec.to_sub K O _ _ v))
    (R2aAbs.leq K O _ _ ?_)
  rw [SU2CharExp.cN_mul K (A * _), SU2CharExp.cN_mul K A, SU2CharExp.cN_mul K (L * L), SU2CharExp.cN_mul K L L, pw4]
  generalize pwR K Q (L * L) = q
  generalize cN K ((2 ^ (a + 16)) ^ L) = y
  generalize cN K (256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1)))) = m
  generalize cN K L = z
  generalize cN K A = b
  lib_ring

/-- **3 ≤ ϑ₃(y)²(1 − y²) at one y** -/
theorem th3_at (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (hd : YMChain.Pos K O (K.add K.one (K.neg y))) (n : Nat)
    (hn0 : O.le (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg y))))) (hy : O.le (cN K 656) (K.mul (cN K 1000) y))
    (N : Nat) (hN : 4 * (2 + n) ≤ N) :
    O.le (cN K 3) (K.mul (K.mul (ThetaBound3.th3 K y N) (ThetaBound3.th3 K y N)) (K.add K.one (K.neg (K.mul y y)))) := by
  have g0 := B2Box.pos_succ K O h1 h10 999
  have hy0 : O.le K.zero y := B2Box.nn_cancel K O _ _ g0 (O.le_trans _ _ _ (B2Box.cN_nn K O h1 656) hy)
  have hy1 : O.le y K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have e1000 : cN K 1000 = K.mul (cN K 40) (cN K 25) := SU2CharExp.cN_mul K 40 25
  cases O.le_total (K.mul (cN K 1000) y) (cN K 960) with
  | inl hu =>
    refine small K O h1 h10 y hy1 _ ?_ hy hu
    have b := blocks K O h1 y hy0 hy1 1 N (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans (by decide) (Nat.le_add_right 2 n))) hN)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) b
    have e : pwR K y (1 * 1) = y := K.one_mul y
    rw [e]
    show _ = K.add K.one (K.mul (K.mul (cN K 2) (K.add K.one K.zero)) (S4 K y))
    generalize cN K 2 = c
    generalize S4 K y = s
    lib_ring
  | inr hu =>
    -- 25 (1 − y) ≤ 1
    have hD : O.le (K.mul (cN K 25) (K.add K.one (K.neg y))) K.one := by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 39)
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hu) (R2aAbs.leq K O _ _ ?_)
      have e960 : cN K 960 = K.mul (cN K 40) (cN K 24) := SU2CharExp.cN_mul K 40 24
      have b : cN K 25 = K.add K.one (cN K 24) := rfl
      rw [e1000, e960, b]
      generalize cN K 24 = x
      generalize cN K 40 = z
      lib_ring
    have p25 := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 24) hd
    have hn' := hn0
    have top : O.le (cN K 4) (K.mul (cN K ((2 + n + 1) * (2 + n + 1))) (K.mul (cN K 25) (K.add K.one (K.neg y)))) := by
      refine O.le_trans _ _ _ hn' (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ ?_) p25.1)
      rw [show (2 + n + 1) * (2 + n + 1) = n + (n * n + 5 * n + 9) by lib_nat]
      exact Nat.le_add_right _ _
    have st : O.le (K.mul (cN K (2 * 2)) (K.mul (cN K 25) (K.add K.one (K.neg y)))) (cN K 4) := by
      have t := O.mul_le_mul_right _ _ _ hD (B2Box.cN_nn K O h1 4)
      rw [K.one_mul] at t
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) t
      exact K.mul_comm _ _
    have ⟨k, hk2, hkn, ka, kb⟩ := scale2 K O h1 _ hd.1 n 2 (Nat.le_refl 2) st top
    have hNk : 4 * k ≤ N := Nat.le_trans (Nat.mul_le_mul_left 4 hkn) hN
    refine large K O h1 h10 y (cN K k) _ hy1 (B2Box.cN_nn K O h1 k) hD ?_ ?_ ?_
    · have b := blocks K O h1 y hy0 hy1 k N hNk
      have be := ThetaLow.bern K O h1 y hy0 hy1 (k * k)
      rw [SU2CharExp.cN_mul K k k] at be
      refine O.le_trans _ _ _ ?_ b
      have u0 : O.le K.zero (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) := by
        apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 24)
        rw [SU2CharExp.cN_mul] at ka
        refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ka) (B2Box.cN_nn K O h1 21)) (R2aAbs.leq K O _ _ ?_)
        have b : cN K 25 = K.add (cN K 4) (cN K 21) := SU2Char.cN_add K 4 21
        rw [b]
        generalize cN K 4 = c4
        generalize cN K 21 = c21
        generalize cN K k = m
        lib_ring
      have sm := s4_mono K O h1 _ _ u0 be
      have t := O.mul_le_mul_right _ _ _ sm (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 k))
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ t) h1) (R2aAbs.leq K O _ _ ?_)
      generalize S4 K (pwR K y (k * k)) = a
      generalize S4 K (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) = b
      generalize K.mul (cN K 2) (cN K k) = c
      lib_ring
    · rw [SU2CharExp.cN_mul] at ka
      have t := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 40) (VHPart.le_sub K O _ _ ka)
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
      have e : cN K 1000 = K.add (cN K 840) (K.mul (cN K 40) (cN K 4)) := by
        rw [← SU2CharExp.cN_mul K 40 4]; exact SU2Char.cN_add K 840 160
      have e' : K.mul (cN K 1000) (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y)))))
          = K.add (cN K 1000) (K.neg (K.mul (cN K 1000) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) := by
        generalize cN K 1000 = a
        generalize cN K k = b
        lib_ring
      rw [e']
      rw [show K.add (cN K 1000) (K.neg (K.mul (cN K 1000) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y)))))
        = K.add (K.add (cN K 840) (K.mul (cN K 40) (cN K 4))) (K.neg (K.mul (K.mul (cN K 40) (cN K 25)) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) by rw [← e, ← e1000]]
      generalize cN K 840 = a
      generalize cN K 40 = b
      generalize cN K 4 = c
      generalize cN K 25 = d
      generalize cN K k = m
      lib_ring
    · -- 9 k² ≥ 4 (k+1)²
      have ⟨r, hr⟩ := VQChunk.le_ex hk2
      have nk : 4 * ((k + 1) * (k + 1)) ≤ 9 * (k * k) := by
        rw [hr, show 9 * ((2 + r) * (2 + r)) = 4 * ((2 + r + 1) * (2 + r + 1)) + (12 * r + 5 * (r * r)) by lib_nat]
        exact Nat.le_add_right _ _
      have c := GaussMom.cN_mono K O h1 _ _ nk
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul K 9, SU2CharExp.cN_mul K k k] at c
      have c' := O.mul_nonneg _ _ p25.1 (VHPart.le_sub K O _ _ c)
      have kb' := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (VHPart.le_sub K O _ _ kb)
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 8)
      have t := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 40) (HeatGoodL.add_nn K O _ _ c' kb')
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ t h1) (R2aAbs.leq K O _ _ ?_)
      have e : K.add (K.mul (cN K 9) (cN K 929)) (K.mul (cN K 40) (K.mul (cN K 4) (cN K 4))) = K.add (K.mul (cN K 9) (cN K 1000)) K.one := by
        rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add]
        show cN K (9000 + 1) = _
        rw [SU2Char.cN_add]
        show K.add _ (K.add K.one K.zero) = K.add (cN K (9 * 1000)) K.one
        rw [show 9 * 1000 = 9000 by rfl]
        generalize cN K 9000 = x
        lib_ring
      have e2 : K.mul (cN K 9) (cN K 929) = K.add (K.add (K.mul (cN K 9) (K.mul (cN K 40) (cN K 25))) K.one) (K.neg (K.mul (cN K 40) (K.mul (cN K 4) (cN K 4)))) := by
        rw [← e1000, ← e]
        generalize K.mul (cN K 9) (cN K 929) = x
        generalize K.mul (cN K 40) (K.mul (cN K 4) (cN K 4)) = y
        lib_ring
      have e3 : ∀ X, K.mul (cN K 9) (K.add (cN K 929) (K.neg (K.mul (cN K 1000) X)))
          = K.add (K.mul (cN K 9) (cN K 929)) (K.neg (K.mul (cN K 9) (K.mul (cN K 1000) X))) := fun X => by
        generalize cN K 9 = a
        generalize cN K 929 = b
        generalize cN K 1000 = c
        lib_ring
      rw [e3, e2, e1000]
      generalize cN K ((k + 1) * (k + 1)) = v
      generalize cN K 40 = b
      generalize cN K 4 = c
      generalize cN K 25 = d
      generalize cN K 9 = f
      generalize cN K k = m
      ring_z


section at_point
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q : R) (hQ : O.le K.zero Q)
  (hd : YMChain.Pos K O (K.add K.one (K.neg Q))) (n : Nat)
  (hK : O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg Q))))

include h1 h10 F hQ hd hK in
/-- **the theta bounds at Q from the box 4 (2 + n) on** -/
theorem th_at (hx1 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) (N : Nat) (hN : 4 * (2 + n) ≤ N) :
      O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q))))
      ∧ B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q N) (th4 K Q N)))
      ∧ B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q N) (AltDiff.tS K (g2 K Q) N))) := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have yl : ∀ i, O.le (ys K Q i) Q := fun i => by
    have l := yle K O Q hQ hQ1 0 i
    rw [Nat.zero_add] at l
    exact l
  have ps : ∀ i, YMChain.Pos K O (K.add K.one (K.neg (ys K Q i))) := fun i => sub_pos K O _ Q (yl i) hd
  have qn : ∀ i, O.le (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg (ys K Q i))))) := fun i => by
    have a := GaussMom.cN_mono K O h1 4 (2 ^ (16 + 16)) (by decide)
    have nn := B2Box.cN_nn K O h1 n
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ nn (B2Box.cN_nn K O h1 25)) (UVRec.to_sub K O _ _ (yl i))
    have d := O.mul_nonneg _ _ (O.mul_nonneg _ _ nn (B2Box.cN_nn K O h1 24)) hd.1
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ a) (UVRec.to_sub K O _ _ hK)) (UVRec.nn_add K O _ _ b d)) ?_
    rw [show cN K 25 = K.add K.one (cN K 24) from rfl]
    generalize cN K 24 = c
    generalize cN K (2 ^ (16 + 16)) = t
    generalize cN K 4 = f
    generalize cN K n = m
    generalize ys K Q i = z
    lib_ring
  have u := yu K O Q hQ hQ1
  have hx : YMChain.Pos K O (K.add K.one (K.neg (K.mul Q Q))) := by
    have e : K.add K.one (K.neg (K.mul Q Q)) = K.add (K.mul Q (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q)) := by lib_ring
    have p := O.mul_nonneg _ _ hQ hd.1
    rw [e]
    exact ⟨HeatGoodL.add_nn K O _ _ p hd.1, DiagRho.add_ne K O _ _ p hd.1 hd.2⟩
  -- lower bounds of the levels
  have l1 : O.le (cN K 9) (K.mul (cN K 10) (ys K Q 1)) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hx1) (R2aAbs.leq K O _ _ ?_)
    show K.add K.one (K.neg (K.mul (K.add K.one (cN K 9)) (K.add K.one (K.neg (K.mul Q Q))))) = K.add (K.mul (K.add K.one (cN K 9)) (K.mul Q Q)) (K.neg (cN K 9))
    generalize cN K 9 = c
    lib_ring
  have l2 : O.le (cN K 81) (K.mul (cN K 100) (ys K Q 2)) := lowsq K O h1 9 10 _ l1
  have l3 : O.le (cN K 6561) (K.mul (cN K 10000) (ys K Q 3)) := lowsq K O h1 81 100 _ l2
  have l3' : O.le (cN K 656) (K.mul (cN K 1000) (ys K Q 3)) := conv K O h1 h10 6561 9999 656 1000 _ (by decide) l3
  have l4 : O.le (cN K 4) (K.mul (cN K 10) (ys K Q 4)) := by
    have a : O.le (cN K 65) (K.mul (cN K 100) (ys K Q 3)) := conv K O h1 h10 6561 9999 65 100 _ (by decide) l3
    exact conv K O h1 h10 (65 * 65) 9999 4 10 _ (by decide) (lowsq K O h1 65 100 _ a)
  have up : ∀ i j, i ≤ j → O.le (K.mul (cN K 1000) (ys K Q j)) (K.mul (cN K 1000) (ys K Q i)) := by
    intro i j h
    obtain ⟨d, e⟩ := VQChunk.le_ex h
    rw [e, K.mul_comm, K.mul_comm (cN K 1000)]
    exact O.mul_le_mul_right _ _ _ (yle K O Q hQ hQ1 i d) (B2Box.cN_nn K O h1 1000)
  have lo : ∀ i, i ≤ 3 → O.le (cN K 656) (K.mul (cN K 1000) (ys K Q i)) := fun i h => O.le_trans _ _ _ l3' (up i 3 h)
  have H0 := th3_at K O h1 h10 (ys K Q 0) (ps 0) n (qn 0) (lo 0 (Nat.zero_le 3))
  have H1 := th3_at K O h1 h10 (ys K Q 1) (ps 1) n (qn 1) (lo 1 (by decide))
  have H2 := th3_at K O h1 h10 (ys K Q 2) (ps 2) n (qn 2) (lo 2 (by decide))
  have H3 := th3_at K O h1 h10 (ys K Q 3) (ps 3) n (qn 3) (lo 3 (by decide))
  -- δ = x⁴/1000
  have g1000 := B2Box.pos_succ K O h1 h10 999
  have px4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hx hx) (B2Box.pos_mul K O _ _ hx hx)
  have pinv : YMChain.Pos K O (F.inv (cN K 1000)) := ⟨F.inv_pos _ g1000.1 g1000.2, OField.inv_ne K O F _ g1000.2 h10⟩
  have pδ := B2Box.pos_mul K O _ _ pinv px4
  have eδ : K.mul (cN K 1000) (K.mul (F.inv (cN K 1000)) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
      = K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) := by
    have i := F.mul_inv _ g1000.2
    generalize K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) = y
    generalize F.inv (cN K 1000) = v at i ⊢
    generalize cN K 1000 = c at i ⊢
    rw [show K.mul c (K.mul v y) = K.mul (K.mul c v) y by lib_ring, i, K.one_mul]
  have N1 : 1 ≤ N := Nat.le_trans (show 1 ≤ 4 * 2 by decide) (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right 2 n)) hN)
  have hT := div_in K O h1 h10 F 1000 (by decide) _ _ (O.le_trans _ _ _ (gauss_tail K O h1 h10 Q hQ hQ1 16 N 1000 (by decide)
    (grow K O h1 Q hQ1 _ n N (to_n n N hN) hK)) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (pw4 K _)) (four_mono K O _ _ hd.1 (one_sq K O Q hQ hQ1))))
  have L := lv K O h1 h10 Q hQ hQ1 hx1 _ pδ.1 (R2aAbs.leq K O _ _ eδ) N N1 hT (H1 N hN) (H2 N hN) (H3 N hN) l4
  have C := chain K O h1 h10 _ _ _ _ _ _ L
  refine ⟨H0 N hN, C.2, ?_⟩
  -- the derivative
  have D := ThetaDeriv.dup_deriv K Q N
  have f2e : AltDiff.tS K (ThetaDup5.f2 K Q) N = th4 K (ys K Q 1) N :=
    ThetaBound.tS_ext K _ _ (fun c => (ThetaBound.pw_sq K Q (c * c)).symm) N
  have f2d : AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K Q (2 * (c * c)))) N = K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N) :=
    tS_smul K (g2 K (ys K Q 1)) _ _ (fun c => by
      show K.mul (cN K (2 * (c * c))) (pwR K Q (2 * (c * c))) = K.mul (cN K 2) (K.mul (cN K (c * c)) (pwR K (K.mul Q Q) (c * c)))
      rw [ThetaBound.pw_sq, SU2CharExp.cN_mul K 2 (c * c)]
      generalize cN K 2 = a
      generalize cN K (c * c) = b
      generalize pwR K Q (2 * (c * c)) = d
      lib_ring) N
  rw [f2e, f2d] at D
  have e : K.add (K.mul (th3 K Q N) (AltDiff.tS K (g2 K Q) N)) (K.mul (AltDiff.tU K (g2 K Q) N) (th4 K Q N))
      = K.add (K.mul (cN K 2) (K.mul (th4 K (ys K Q 1) N) (K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N)))) (ThetaDeriv.errD K Q N).2 := by
    refine D.trans ?_
    rw [show ∀ a b c : R, K.add (K.add (K.mul a b) (K.mul b a)) c = K.add (K.mul (cN K 2) (K.mul a b)) c from fun a b c => by
      show _ = K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul a b)) c
      lib_ring]
  have V1n := ThetaDBound.tU_nn K O h1 (g2 K (ys K Q 1)) (g2_nn K O h1 _ (u 1).1) N
  have hD : B K O (K.mul (cN K 2) (AltDiff.tU K (g2 K (ys K Q 1)) N)) (K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N)) :=
    b_smul K O _ _ _ (B2Box.cN_nn K O h1 2) (tS_abs K O h1 _ (g2_nn K O h1 _ (u 1).1) N)
  have hE : B K O (K.mul (F.inv (cN K 1000)) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
      (ThetaDeriv.errD K Q N).2 := by
    refine b_mono K O _ _ _ (ThetaDErr3.derr K O h1 Q hQ hQ1 N) ?_
    rw [N0CellC.sumN_const]
    exact err_le K O h1 Q Q _ hQ hQ1 hQ (O.le_refl _) N _ (n2 N) hT
  have hz : O.le (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul (ys K Q 1) (ys K Q 1)))) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ (ydec K O Q hQ hQ1 1)) (R2aAbs.leq K O _ _ ?_)
    show K.add (K.mul Q Q) (K.neg (K.mul (ys K Q 1) (ys K Q 1))) = _
    generalize K.mul (ys K Q 1) (ys K Q 1) = a
    lib_ring
  exact deriv K O h1 h10 _ _ _ _ _ _ _ _ _ _ _ _ hx hx1 pδ.1 (R2aAbs.leq K O _ _ eδ) hz (dd K O (ys K Q 1))
    (ThetaDBound.tU_nn K O h1 _ (g2_nn K O h1 Q hQ) N) V1n (var_le' K O h1 Q hQ hQ1 N) (var_le' K O h1 (ys K Q 1) (u 1).1 (u 1).2 N)
    hD hE e C.1 C.2 F


include h1 h10 F hQ hd hK in
/-- **the window facts at Q for every r' ≥ 4 (2 + n)** -/
theorem wd_at (r s w : R) (C : VLrBaseB.Cx K O Q r s w) (r' : Nat) (hr' : 4 * (2 + n) ≤ r') : VLrBaseB.Wd K O Q s w r' := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have xw : O.le (K.add K.one (K.neg Q)) w :=
    O.le_trans _ _ _ (one_sq K O Q hQ hQ1) (VLrBaseB.ctx K O h1 h10 Q r s w C).2.2.1
  have sd : O.le (K.add K.one (K.neg Q)) s := by
    have a := O.mul_nonneg _ _ C.hs.1 (UVRec.to_sub K O _ _ hQ1)
    have e : K.mul Q s = K.add K.one (K.neg Q) := by
      have t := C.hr
      rw [C.hrs] at t
      rw [← t]
      lib_ring
    refine UVRec.of_cert K O _ _ _ a ?_
    rw [show K.mul s (K.add K.one (K.neg Q)) = K.add s (K.neg (K.mul Q s)) by lib_ring, e]
  have up : r' ≤ 2 * (r' + 1) + 1 := by
    rw [show 2 * (r' + 1) + 1 = r' + (r' + 3) by lib_nat]; exact Nat.le_add_right _ _
  have up2 : r' ≤ 2 * r' + 1 + 1 := by
    rw [show 2 * r' + 1 + 1 = r' + (r' + 2) by lib_nat]; exact Nat.le_add_right _ _
  have nr := to_n n r' hr'
  refine ⟨fun N hN => th_at K O h1 h10 F Q hQ hd n hK C.hx10 N (Nat.le_trans (Nat.le_trans hr' up) hN), ?_, ?_⟩
  · exact O.le_trans _ _ _ (gauss_tail K O h1 h10 Q hQ hQ1 16 _ 60000 (by decide) (grow K O h1 Q hQ1 _ n _ (Nat.le_trans nr up) hK))
      (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (pw4 K _)) (four_mono K O _ _ hd.1 xw))
  · have t := VTailEv.cap K O h1 Q hQ hQ1 (2 * r' + 1 + 1) 1 ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) (VGgTail.one_le _) (Nat.le_refl _)
    have e : K.mul (cN K 1) (pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1))) = pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) := by
      show K.mul (K.add K.one K.zero) _ = _
      generalize pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) = p
      lib_ring
    rw [e] at t
    have g := gauss_tail K O h1 h10 Q hQ hQ1 16 (2 * r' + 1 + 1) 10 (by decide) (grow K O h1 Q hQ1 _ n _ (Nat.le_trans nr up2) hK)
    have dd := O.mul_nonneg _ _ (O.mul_nonneg _ _ hd.1 hd.1) hd.1
    have g3 : O.le (pwR K (K.add K.one (K.neg Q)) 4) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q))) := by
      rw [pw4]
      exact UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ dd hQ) (by lib_ring)
    refine O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 10) t) (O.le_trans _ _ _ g (O.le_trans _ _ _ g3 ?_))
    exact MKDecFlow.mul_mono K O _ _ _ _ (O.mul_nonneg _ _ hd.1 hd.1) C.hs.1 (VTh3Lo.sq_mono K O _ _ hd.1 sd) sd

end at_point

end WindowLin

#print axioms WindowLin.nat_gauss
#print axioms WindowLin.gauss_tail
#print axioms WindowLin.th3_at
#print axioms WindowLin.th_at
#print axioms WindowLin.wd_at
