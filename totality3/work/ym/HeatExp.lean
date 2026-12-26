/-
  ym/HeatExp — T45, MK-start: the strict row of the squared heat list with an explicit gain, pointwise in Q.
  ym/HeatUni.row_uni finds the gain ε from the Archimedean property.  Here, with h = 1/2 and any n with n (1−Q) ≥ 2³²:
    nat_exp    64 n⁵ ≤ 2ⁿ for n ≥ 64
    pw_low     Q^((m+2)²+1) ≥ h^(10n) for m ≤ k+3, where k is the crossover, k (1−Q) ≤ 1 ≤ (k+1)(1−Q)
    cc_low     Q^((m+2)²+1) ≤ c(m): one term of the sum
    row_exp    **(m+1) h(m+1) ≤ (m+2) Q^(2m+3) (1 − h^(11n)) h(m) for all m and all lengths M ≥ 5n + 15**
  The gain is exponential in 1/(1−Q), and the coefficients beyond a length of the same order are Gaussian, hence smaller still.
  No Archimedean hypothesis.  Lean 4 core only, no axioms.
-/
import ym.WindowLin

namespace HeatExp

open YMChain LinkIntegral SU2Char HeatR HeatPair MigdalCone CgSplit VLrRec VBoxRec VGgCore VLrBaseB HeatMargin HeatHalfJoin MKSplit HeatLowPf
open HeatUni (RowE row_low' row_mid' cross2)

/-! ## natural numbers -/

theorem pw_le (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨d, hd⟩ := VQChunk.le_ex h
  rw [hd, WilsonGoodAll.pw_add]
  have t := Nat.mul_le_mul (Nat.le_refl (2 ^ a)) (LevelPick.one_pw 2 (by decide) d)
  rw [Nat.mul_one] at t
  exact t

theorem div16 : ∀ n : Nat, ∃ m r, n = 16 * m + r ∧ r ≤ 15
  | 0 => ⟨0, 0, rfl, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨m, r, e, h⟩ := div16 n
    cases Nat.lt_or_ge r 15 with
    | inl g => exact ⟨m, r + 1, by rw [e]; rfl, g⟩
    | inr g => exact ⟨m + 1, 0, by rw [e, Nat.le_antisymm h g]; lib_nat, Nat.zero_le _⟩

theorem fifth (d c x : Nat) : d * ((c * x) * (c * x) * ((c * x) * (c * x)) * (c * x)) = d * (c * c * (c * c) * c) * (x * x * (x * x) * x) := by
  lib_nat

theorem nat_exp (n : Nat) (h : 64 ≤ n) : 64 * (n * n * (n * n) * n) ≤ 2 ^ n := by
  obtain ⟨m, r, e, hr⟩ := div16 n
  have m3 : 3 ≤ m := by
    cases Nat.lt_or_ge m 3 with
    | inr g => exact g
    | inl g =>
      rw [e] at h
      exact absurd (Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.le_of_lt_succ g)) hr)) (by decide)
  have n1 : n ≤ 16 * 2 ^ m := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 16 (WindowLin.succ_pw m))
    rw [e, show 16 * (m + 1) = 16 * m + 16 by lib_nat]
    exact Nat.add_le_add_left (Nat.le_succ_of_le hr) _
  have n2 := Nat.mul_le_mul n1 n1
  refine Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.mul_le_mul (Nat.mul_le_mul n2 n2) n1)) ?_
  rw [fifth, show 64 * (16 * 16 * (16 * 16) * 16) = 2 ^ 26 from rfl, ← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add, ← WilsonGoodAll.pw_add]
  apply pw_le
  obtain ⟨s, hs⟩ := VQChunk.le_ex m3
  rw [e, hs, show 16 * (3 + s) + r = 26 + (3 + s + (3 + s) + (3 + s + (3 + s)) + (3 + s)) + (7 + 11 * s + r) by lib_nat]
  exact Nat.le_add_right _ _

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 in
/-- one term of the sum -/
theorem cc_low (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (n : Nat) : ∀ L, n + 1 ≤ L → O.le (pwR K Q ((n + 2) * (n + 2) + 1)) (cc K Q L n) := by
  intro L hL
  have one4 : ∀ x : R, O.le K.zero x → O.le x (VBoxRec.four K x) := fun x hx =>
    lby K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) hx) (by unfold VBoxRec.four cN; ring_z)
  have cp : ∀ j a b, a ≤ b → O.le (pwR K Q b) (K.mul (cN K (j + 1)) (pwR K Q a)) := fun j a b hab => by
    have x := UVRec.to_sub K O _ _ (ConeBound.pw_anti K O h1 Q hQ hQ1 _ _ hab)
    have y := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 j) (ThetaDup5.pw_nn K O Q hQ h1 a)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ x y) ?_
    rw [show cN K (j + 1) = K.add K.one (cN K j) from rfl]
    lib_ring
  cases halves n with
  | inl hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    have a0 : O.le (pwR K Q ((2 * p + 2) * (2 * p + 2) + 1)) (wgt K Q (2 * p + 2 + 2 * 0) (2 * 0)) := by
      have e : wgt K Q (2 * p + 2 + 2 * 0) (2 * 0) = K.mul (cN K ((2 * p + 1) * (2 * p + 2) + (2 * p + 1) + 1)) (pwR K Q ((2 * p + 2) * (2 * p + 2) + 0 * 0)) := by
        show K.mul (K.add (cN K ((2 * p + 2) * (2 * p + 2))) (K.neg K.zero)) (pwR K Q ((2 * p + 2) * (2 * p + 2) + 0 * 0)) = _
        rw [show (2 * p + 2) * (2 * p + 2) = (2 * p + 1) * (2 * p + 2) + (2 * p + 1) + 1 by lib_nat]
        lib_ring
      rw [e]
      exact cp _ _ _ (Nat.le_succ _)
    · have hQn := hQ
      obtain ⟨t, ht⟩ := LibNatSub.le_ex hL
      have hd : L - (p + 0) = (p + t) + 1 := by
        rw [ht, show 2 * p + 1 + t = (p + t + 1) + (p + 0) by lib_nat]
        exact LibNatSub.add_sub_r _ _
      have nn : ∀ c, c < p + 1 → O.le K.zero (HeatCg.mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) := fun c hc =>
        VBoxRec.mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => wgt_nn K O h1 Q hQn _ _
          (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc)) (by
            rw [show 2 * p + 2 + 2 * t = 2 * p + (2 + 2 * t) by lib_nat]
            exact Nat.le_add_right _ _)))) _
      have a := first_le K O (fun c => HeatCg.mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) p nn
      have b := first_le K O (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * 0)) (p + t) (fun t _ => wgt_nn K O h1 Q hQn _ _ (Nat.zero_le _))
      rw [← hd] at b
      rw [cc_even]
      have n0 := HeatLRPair.sumN_nn_lt K O _ (p + 1) nn
      exact O.le_trans _ _ _ a0 (O.le_trans _ _ _ b (O.le_trans _ _ _ a (one4 _ n0)))
  | inr hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    have a0 : O.le (pwR K Q ((2 * p + 1 + 2) * (2 * p + 1 + 2) + 1)) (wgt K Q (2 * p + 3 + 2 * 0) (2 * 0 + 1)) := by
      have e : wgt K Q (2 * p + 3 + 2 * 0) (2 * 0 + 1) = K.mul (cN K (4 * (p * p) + 12 * p + 7 + 1)) (pwR K Q ((2 * p + 3) * (2 * p + 3) + 1 * 1)) := by
        show K.mul (K.add (cN K ((2 * p + 3) * (2 * p + 3))) (K.neg (cN K 1))) (pwR K Q ((2 * p + 3) * (2 * p + 3) + 1 * 1)) = _
        rw [show cN K ((2 * p + 3) * (2 * p + 3)) = K.add (cN K (4 * (p * p) + 12 * p + 7 + 1)) (cN K 1) by
          rw [← SU2Char.cN_add K, show (2 * p + 3) * (2 * p + 3) = 4 * (p * p) + 12 * p + 7 + 1 + 1 by lib_nat]]
        generalize cN K (4 * (p * p) + 12 * p + 7 + 1) = u
        generalize cN K 1 = v
        lib_ring
      rw [e]
      exact cp _ _ _ (Nat.le_refl _)
    · have hQn := hQ
      obtain ⟨t, ht⟩ := LibNatSub.le_ex hL
      have hd : L - (p + 0 + 1) = (p + t) + 1 := by
        rw [ht, show 2 * p + 1 + 1 + t = (p + t + 1) + (p + 0 + 1) by lib_nat]
        exact LibNatSub.add_sub_r _ _
      have nn : ∀ c, c < p + 1 → O.le K.zero (HeatCg.mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) := fun c hc =>
        VBoxRec.mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => wgt_nn K O h1 Q hQn _ _
          (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc))) (by
            rw [show 2 * p + 3 + 2 * t = 2 * p + 1 + (2 + 2 * t) by lib_nat]
            exact Nat.le_add_right _ _)))) _
      have a := first_le K O (fun c => HeatCg.mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) p nn
      have wn : ∀ t, O.le K.zero (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) := fun t => wgt_nn K O h1 Q hQn _ _ (by
        rw [show 2 * p + 3 + 2 * t = 2 * 0 + 1 + (2 * p + 2 + 2 * t) by lib_nat]
        exact Nat.le_add_right _ _)
      have b := first_le K O (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (p + t) (fun t _ => wn t)
      rw [← hd] at b
      have s0 := HeatLRPair.sumN_nn_lt K O (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)) (fun t _ => wn t)
      have dbl : O.le (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))
          (HeatCg.mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))) := by
        refine lby K O _ _ _ s0 ?_
        show _ = K.add (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))) (K.neg _)
        generalize QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)) = x
        lib_ring
      rw [cc_odd]
      have n0 := HeatLRPair.sumN_nn_lt K O _ (p + 1) nn
      exact O.le_trans _ _ _ a0 (O.le_trans _ _ _ b (O.le_trans _ _ _ dbl (O.le_trans _ _ _ a (one4 _ n0))))


/-! ## powers of one half -/

section half
variable (h : R) (hh : O.le K.zero h) (eh : K.add h h = K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)

include h1 hh eh hQ hQ1 in
theorem half_b (j : Nat) (hj : O.le (K.mul (cN K (2 * j)) (K.add K.one (K.neg Q))) K.one) : O.le h (pwR K Q j) := by
  refine O.le_trans _ _ _ ?_ (ThetaLow.bern K O h1 Q hQ hQ1 j)
  have a := O.mul_nonneg _ _ hh (UVRec.to_sub K O _ _ hj)
  refine UVRec.of_cert K O _ _ _ a ?_
  have z : K.mul (K.add K.one (K.neg (K.add h h))) (K.add K.one (K.neg (K.mul (cN K j) (K.add K.one (K.neg Q))))) = K.zero := by
    rw [eh]
    lib_ring
  refine Eq.trans (b := K.add (K.mul h (K.add K.one (K.neg (K.mul (cN K (2 * j)) (K.add K.one (K.neg Q))))))
    (K.mul (K.add K.one (K.neg (K.add h h))) (K.add K.one (K.neg (K.mul (cN K j) (K.add K.one (K.neg Q))))))) ?_ (by rw [z]; lib_ring)
  rw [show 2 * j = j + j by lib_nat, SU2Char.cN_add]
  lib_ring

include h1 h10 hh eh hQ hQ1 in
theorem pw_low (h20 : O.le (K.mul (cN K 20) (K.add K.one (K.neg Q))) K.one) (k n m : Nat)
    (k1 : O.le (K.mul (cN K k) (K.add K.one (K.neg Q))) K.one) (k2 : O.le K.one (K.mul (cN K (k + 1)) (K.add K.one (K.neg Q))))
    (kn : k ≤ n) (hm : m ≤ k + 3) : O.le (pwR K h (10 * n)) (pwR K Q ((m + 2) * (m + 2) + 1)) := by
  have dn := UVRec.to_sub K O _ _ hQ1
  have k18 : 18 ≤ k := by
    cases Nat.lt_or_ge k 18 with
    | inr g => exact g
    | inl g =>
      refine absurd (UpperRat.reflect K O h1 h10 20 19 ?_) (by decide)
      have a := UVRec.to_sub K O _ _ (O.le_trans _ _ _ k2 (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ (Nat.le_of_lt g))) dn))
      have a' := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 20) a
      have b' := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 19) (UVRec.to_sub K O _ _ h20)
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a' b') ?_
      show _ = K.add (K.mul (cN K 20) (K.add (K.mul (cN K 19) (K.add K.one (K.neg Q))) (K.neg K.one))) _
      generalize cN K 20 = x
      generalize cN K 19 = y
      lib_ring
  obtain ⟨a, ha1, ha2⟩ : ∃ a, 2 * a ≤ k ∧ k ≤ 2 * a + 1 := by
    cases halves k with
    | inl g => obtain ⟨i, hi⟩ := g; exact ⟨i, Nat.le_of_eq hi.symm, by rw [hi]; exact Nat.le_succ _⟩
    | inr g => obtain ⟨i, hi⟩ := g; exact ⟨i, by rw [hi]; exact Nat.le_succ _, Nat.le_of_eq hi⟩
  have a6 : 6 ≤ a := by
    cases Nat.lt_or_ge a 6 with
    | inr g => exact g
    | inl g => exact absurd (Nat.le_trans k18 (Nat.le_trans ha2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt g))))) (by decide)
  have an : a ≤ n := by
    refine Nat.le_trans (Nat.le_trans ?_ ha1) kn
    rw [show 2 * a = a + a by lib_nat]
    exact Nat.le_add_right _ _
  have hb := half_b K O h1 h hh eh Q hQ hQ1 a (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ ha1) dn) k1)
  have p := TuranAll.pw_mono K O h1 h _ hh hb (10 * n)
  rw [WindowLin.pw_pw] at p
  refine O.le_trans _ _ _ p (ConeBound.pw_anti K O h1 Q hQ hQ1 _ _ ?_)
  have m3 : m + 2 ≤ 3 * a := by
    obtain ⟨s, hs⟩ := VQChunk.le_ex a6
    refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hm (Nat.add_le_add_right ha2 3)) 2) ?_
    rw [hs, show 3 * (6 + s) = 2 * (6 + s) + 1 + 3 + 2 + s by lib_nat]
    exact Nat.le_add_right _ _
  have a1 : 1 ≤ a * a := Nat.le_trans (by decide) (Nat.mul_le_mul a6 a6)
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul m3 m3) a1) ?_
  rw [show 3 * a * (3 * a) + a * a = a * (10 * a) by lib_nat]
  exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left 10 an)

end half

include h1 h10 in
/-- **the strict row with an explicit gain** -/
theorem row_exp (F : OField.OF K O) (h : R) (hh : O.le K.zero h) (eh : K.add h h = K.one) (Q : R)
    (h19 : O.le (cN K 19) (K.mul (cN K 20) Q)) (hd : YMChain.Pos K O (K.add K.one (K.neg Q))) (n : Nat)
    (hK : O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg Q)))) (M : Nat) (hJ : 5 * n + 15 ≤ M) (m : Nat) :
    RowE K O Q (pwR K h (11 * n)) M m := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have hQp : YMChain.Pos K O Q := by
    have p20 := B2Box.pos_succ K O h1 h10 19
    refine ⟨B2Box.nn_cancel K O _ _ p20 (O.le_trans _ _ _ (c 19) h19), fun z => ?_⟩
    have p19 := B2Box.pos_succ K O h1 h10 18
    rw [z] at h19
    exact p19.2 (O.le_antisymm _ _ (O.le_trans _ _ _ h19 (R2aAbs.leq K O _ _ (by lib_ring))) p19.1)
  have hQ0 := hQp.1
  have h20 : O.le (K.mul (cN K 20) (K.add K.one (K.neg Q))) K.one := by
    refine UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ h19) ?_
    rw [show cN K 20 = K.add K.one (cN K 19) from rfl]
    generalize cN K 19 = x
    lib_ring
  have nbig : 2 ^ (16 + 16) ≤ n := by
    refine UpperRat.reflect K O h1 h10 _ _ (O.le_trans _ _ _ hK ?_)
    exact UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (c n) hQ0) (by lib_ring)
  have n64 : 64 ≤ n := Nat.le_trans (by decide) nbig
  have n1 : 1 ≤ n := Nat.le_trans (by decide) n64
  have hN' : O.le K.one (K.mul (cN K n) (K.add K.one (K.neg Q))) := by
    have z := GaussMom.cN_mono K O h1 1 (2 ^ (16 + 16)) (by decide)
    rw [SU2CharExp.cN_one] at z
    exact O.le_trans _ _ _ z hK
  have pN := SU2CharExp.pos_of_ge_one K O h1 h10 n n1
  obtain ⟨u, hu, en⟩ := pdiv K O h10 F K.one (cN K n) ⟨h1, h10⟩ pN
  have u3 : O.le (K.mul (cN K 3) u) K.one := by
    have t := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 3 n (Nat.le_trans (by decide) n64)) hu.1
    rw [en] at t
    exact t
  have u1 : O.le u K.one := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ u3) (O.mul_nonneg _ _ (c 2) hu.1)) ?_
    rw [show cN K 3 = K.add K.one (cN K 2) from rfl]
    lib_ring
  have du : O.le u (K.add K.one (K.neg Q)) := by
    refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hu.1 (UVRec.to_sub K O _ _ hN')) ?_
    have z : K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg (K.mul (cN K n) u))) = K.zero := by rw [en]; lib_ring
    refine Eq.trans (b := K.add (K.mul u (K.add (K.mul (cN K n) (K.add K.one (K.neg Q))) (K.neg K.one)))
      (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg (K.mul (cN K n) u))))) (by lib_ring) (by rw [z]; lib_ring)
  have hμ := B2Box.pos_mul K O _ _ hu hu
  have μu : O.le (K.mul u u) u := UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hu.1 (UVRec.to_sub K O _ _ u1)) (by lib_ring)
  have hμu := O.le_trans _ _ _ μu du
  have m1 := O.le_trans _ _ _ μu u1
  have h2 : K.mul (cN K 2) h = K.one := by
    rw [← eh]
    show K.mul (K.add K.one (K.add K.one K.zero)) h = _
    lib_ring
  have hle : O.le h K.one := UVRec.of_cert K O _ _ _ hh (by rw [← eh]; lib_ring)
  have hp : YMChain.Pos K O h := ⟨hh, fun z => h10 (by rw [← eh, z]; lib_ring)⟩
  have pe := VLrSeq.pos_pwR K O h1 h10 h hp (10 * n)
  have e1 := Tail.pw_le_one K O h1 h hh hle (10 * n)
  have vn := ThetaDup5.pw_nn K O h hh h1 n
  -- 64 n⁵ hⁿ ≤ 1
  have T : O.le (K.mul (cN K (64 * (n * n * (n * n) * n))) (pwR K h n)) K.one := by
    refine O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (nat_exp n n64)) vn) (R2aAbs.leq K O _ _ ?_)
    rw [UpperRat.pw_c, ← GKS2.pwR_mul, h2]
    exact LinkIntegral.pw_one' K n
  have e64 : cN K 64 = K.mul (K.mul (cN K 2) (K.mul (cN K 2) (cN K 2))) (K.mul (cN K 2) (K.mul (cN K 2) (cN K 2))) := by
    rw [← SU2CharExp.cN_mul K 2 2, ← SU2CharExp.cN_mul K 2 (2 * 2), ← SU2CharExp.cN_mul K (2 * (2 * 2)) (2 * (2 * 2))]
  have e4 : cN K 4 = K.mul (cN K 2) (cN K 2) := SU2CharExp.cN_mul K 2 2
  -- 64 n³ hⁿ ≤ u²
  have S : O.le (K.mul (K.mul (cN K 64) (K.mul (cN K n) (K.mul (cN K n) (cN K n)))) (pwR K h n)) (K.mul u u) := by
    refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hμ.1 (UVRec.to_sub K O _ _ T)) ?_
    rw [SU2CharExp.cN_mul K 64, SU2CharExp.cN_mul K (n * n * (n * n)), SU2CharExp.cN_mul K (n * n) (n * n), SU2CharExp.cN_mul K n n]
    generalize cN K 64 = s
    generalize pwR K h n = v
    generalize cN K n = N at en
    have z : K.mul (K.mul (K.mul s (K.mul N (K.mul N N))) v) (K.add (K.mul (K.mul N u) (K.mul N u)) (K.neg K.one)) = K.zero := by rw [en]; lib_ring
    refine Eq.trans (b := K.add (K.mul (K.mul u u) (K.add K.one (K.neg (K.mul (K.mul s (K.mul (K.mul (K.mul N N) (K.mul N N)) N)) v))))
      (K.mul (K.mul (K.mul s (K.mul N (K.mul N N))) v) (K.add (K.mul (K.mul N u) (K.mul N u)) (K.neg K.one)))) (by lib_ring) (by rw [z]; lib_ring)
  have eε : pwR K h (11 * n) = K.mul (pwR K h n) (pwR K h (10 * n)) := by
    rw [show 11 * n = n + 10 * n by lib_nat, GKS.pwR_add]
  have hε := VLrSeq.pos_pwR K O h1 h10 h hp (11 * n)
  have ε2 : O.le (K.mul (cN K 2) (pwR K h (11 * n))) (K.mul u u) := by
    have g : 2 ≤ 64 * (n * n * n) := Nat.le_trans (by decide) (Nat.mul_le_mul_left 64 (Nat.mul_le_mul (Nat.mul_le_mul n1 n1) n1))
    have a := UVRec.to_sub K O _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ g) vn)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) vn) (UVRec.to_sub K O _ _ e1)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ a b) (UVRec.to_sub K O _ _ S)) ?_
    rw [eε, SU2CharExp.cN_mul K 64, SU2CharExp.cN_mul K (n * n), SU2CharExp.cN_mul K n n]
    generalize cN K 64 = s
    generalize cN K 2 = t
    generalize pwR K h n = v
    generalize pwR K h (10 * n) = e
    generalize cN K n = N
    lib_ring
  have ε21 := O.le_trans _ _ _ ε2 m1
  have ε1 : O.le K.zero (K.add K.one (K.neg (pwR K h (11 * n)))) := by
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ε21) hε.1) (R2aAbs.leq K O _ _ ?_)
    unfold cN
    ring_z
  have g1 : O.le K.one (K.mul (K.add K.one (K.mul u u)) (K.add K.one (K.neg (pwR K h (11 * n))))) := by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ε2) (O.mul_nonneg _ _ hε.1 (UVRec.to_sub K O _ _ m1))) ?_
    generalize pwR K h (11 * n) = e
    unfold cN
    ring_z
  obtain ⟨r, s, w, C⟩ : ∃ r s w, Cx K O Q r s w := ⟨_, _, _, VLrClose.par_cx K O h1 h10 F Q hQ0 hQp.2 hd h19⟩
  have cx := ctx K O h1 h10 Q r s w C
  have hwp := cx.2.2.2.2.1
  have uw : O.le u w := O.le_trans _ _ _ du (O.le_trans _ _ _ (WindowLin.one_sq K O Q hQ0 hQ1) cx.2.2.1)
  have W : ∀ r', 4 * (2 + n) ≤ r' → Wd K O Q s w r' := fun r' hr => WindowLin.wd_at K O h1 h10 F Q hQ0 hd n hK r s w C r' hr
  obtain ⟨k, kN, k1, k2⟩ := cross2 K O h1 h10 _ n hN'
  have hk3 : O.le K.one (K.mul (cN K (k + 3)) (K.add (K.add K.one (K.neg Q)) (K.neg (K.mul u u)))) := by
    have km := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.add_le_add_right kN 3)) hμ.1
    have b := O.mul_nonneg _ _ hu.1 (UVRec.to_sub K O _ _ u3)
    have d2 := O.mul_nonneg _ _ (c 2) (UVRec.to_sub K O _ _ du)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ k2) (UVRec.to_sub K O _ _ km)) (UVRec.nn_add K O _ _ b d2)) ?_
    rw [show cN K (k + 3) = K.add K.one (K.add K.one (cN K (k + 1))) from rfl, SU2Char.cN_add K n 3]
    generalize cN K (k + 1) = x
    generalize cN K n = N at en
    have z : K.mul u (K.add K.one (K.neg (K.mul N u))) = K.zero := by rw [en]; lib_ring
    generalize cN K 3 = c3
    refine Eq.trans (b := K.add (K.add (K.add (K.add (K.mul x (K.add K.one (K.neg Q))) (K.neg K.one))
        (K.add (K.mul (K.add N c3) (K.mul u u)) (K.neg (K.mul (K.add K.one (K.add K.one x)) (K.mul u u)))))
        (K.add (K.mul u (K.add K.one (K.neg (K.mul c3 u)))) (K.mul (cN K 2) (K.add (K.add K.one (K.neg Q)) (K.neg u)))))
      (K.mul u (K.add K.one (K.neg (K.mul N u))))) ?_ (by rw [z]; lib_ring)
    · show _ = K.add (K.add _ (K.add _ (K.mul (K.add K.one (K.add K.one K.zero)) _))) _
      lib_ring
  have hkn : ∀ n, k + 2 ≤ n → O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg (K.mul u u)))) := fun n hn =>
    O.le_trans _ _ _ hk3 (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ hn)) (UVRec.to_sub K O _ _ hμu))
  have hM : k + 7 + 4 * (2 + n) ≤ M := by
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right kN 7) _) (Nat.le_trans (Nat.le_of_eq ?_) hJ)
    lib_nat
  have cnn := cc_nn K O h1 Q hQ0 M
  cases Nat.lt_or_ge m (k + 2) with
  | inr hn =>
    refine row_mid' K O h1 h10 Q _ (K.mul u u) hQp hQ1 M m hμ.1 hμu (hkn m hn) g1 ε1 ?_
    have t := cnn (m + 1)
    rw [cc_hc] at t
    exact B2Box.nn_cancel K O _ _ (kp_pos K O h1 h10 Q hQp) t
  | inl hn =>
    have hn1 : m ≤ k + 1 := Nat.le_of_lt_succ hn
    obtain ⟨t, ht⟩ := VQChunk.le_ex hM
    have hLb : M = k + 2 + 4 * (2 + n) + t + 1 + 4 := by rw [ht]; lib_nat
    -- D = h³ u² e
    have hU := O.mul_nonneg _ _ hμ.1 pe.1
    have hD := O.mul_nonneg _ _ (O.mul_nonneg _ _ hh (O.mul_nonneg _ _ hh hh)) hU
    have eD : K.mul (cN K 4) (K.mul (K.mul h (K.mul h h)) (K.mul (K.mul u u) (pwR K h (10 * n)))) = K.mul h (K.mul (K.mul u u) (pwR K h (10 * n))) := by
      rw [e4, show K.mul (K.mul (cN K 2) (cN K 2)) (K.mul (K.mul h (K.mul h h)) (K.mul (K.mul u u) (pwR K h (10 * n))))
        = K.mul (K.mul (K.mul (cN K 2) h) (K.mul (cN K 2) h)) (K.mul h (K.mul (K.mul u u) (pwR K h (10 * n)))) by
          generalize cN K 2 = a
          lib_ring, h2]
      lib_ring
    have Uw : O.le (K.mul (K.mul u u) (pwR K h (10 * n))) w :=
      O.le_trans _ _ _ (UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hμ.1 (UVRec.to_sub K O _ _ e1)) (by lib_ring)) (O.le_trans _ _ _ μu uw)
    have b20 : ∀ j, 2 * j ≤ 20 → O.le h (pwR K Q j) := fun j hj =>
      half_b K O h1 h hh eh Q hQ0 hQ1 j (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hj) hd.1) h20)
    have q3 := b20 3 (by decide)
    have q6 := b20 6 (by decide)
    have e6 : pwR K Q 6 = K.mul (pwR K Q 2) (K.mul (pwR K Q 2) (pwR K Q 2)) := by
      rw [← GKS.pwR_add, ← GKS.pwR_add]
    rw [e6] at q6
    generalize hDD : K.mul (K.mul h (K.mul h h)) (K.mul (K.mul u u) (pwR K h (10 * n))) = D at hD eD
    have st := start_box K O h1 h10 F Q r s w C (k + 2 + 4 * (2 + n) + t) (W _ (Nat.le_trans (Nat.le_add_left (4 * (2 + n)) (k + 2)) (Nat.le_add_right _ t))) D
      (by rw [eD]; exact MKDecFlow.mul_mono K O _ _ _ _ hh hwp.1 q3 Uw) (by rw [eD]; exact MKDecFlow.mul_mono K O _ _ _ _ hh hwp.1 q6 Uw) hD
    rw [← hLb] at st
    have k4 : k + 3 + 1 ≤ M := Nat.le_trans (by
      rw [show k + 7 + 4 * (2 + n) = k + 3 + 1 + (3 + 4 * (2 + n)) by lib_nat]
      exact Nat.le_add_right _ _) hM
    have z3 : O.le (K.mul (cN K 4) D) (K.mul (K.mul (K.mul u u) (pwR K Q 3)) (pwR K h (10 * n))) := by
      rw [eD]
      exact UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hU (UVRec.to_sub K O _ _ q3)) (by lib_ring)
    have E : ∀ j, j ≤ k + 3 → O.le (pwR K h (10 * n)) (cc K Q M j) := fun j hj =>
      O.le_trans _ _ _ (pw_low K O h1 h10 h hh eh Q hQ0 hQ1 h20 k n j k1 k2 kN hj) (cc_low K O h1 Q hQ0 hQ1 j M (Nat.le_trans (Nat.succ_le_succ hj) k4))
    have hE : ∀ j, (j = k + 2 ∨ j = k + 3) → O.le (hs K Q D j) (TT K Q (cc K Q M) j) := by
      intro j hj
      cases hj with
      | inl em =>
        subst em
        exact end_box K O h1 h10 Q (K.mul u u) D _ hQp hQ1 (k + 2) M hμ.1 hμu (hkn _ (Nat.le_refl _)) hD z3 (E _ (Nat.le_succ _))
      | inr em =>
        subst em
        exact end_box K O h1 h10 Q (K.mul u u) D _ hQp hQ1 (k + 3) M hμ.1 hμu (hkn _ (Nat.le_succ _)) hD z3 (E _ (Nat.le_refl _))
    have mg := box_margin K O h1 h10 F Q r s w C (4 * (2 + n)) W k k1 k2 D M hM st.1 st.2.1 hE m hn1
    have tt := VLrBoxT.box_tt K O h1 h10 F Q r s w C (4 * (2 + n)) W k k1 k2 M hM
    have ub := cn_ub K O h1 h10 Q hQ0 hQ1 (cc K Q M) cnn tt m
    -- c(0) ≤ 4 n²
    have c0B : O.le (cc K Q M 0) (K.mul (cN K 4) (K.mul (cN K n) (cN K n))) := by
      have dw := MKDecFlow.mul_mono K O _ _ _ _ hu.1 hwp.1 du uw
      have nn2 := O.mul_nonneg _ _ (c n) (c n)
      have a := O.mul_nonneg _ _ nn2 (UVRec.to_sub K O _ _ st.2.2)
      have b := O.mul_nonneg _ _ nn2 (O.mul_nonneg _ _ (UVRec.to_sub K O _ _ dw) (cnn 0))
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a b) ?_
      generalize cc K Q M 0 = x
      generalize cN K 4 = f
      generalize cN K n = N at en
      have z : K.mul x (K.add (K.mul (K.mul N u) (K.mul N u)) (K.neg K.one)) = K.zero := by rw [en]; lib_ring
      refine Eq.trans (b := K.add (K.add (K.mul (K.mul N N) (K.add f (K.neg (K.mul (K.mul (K.add K.one (K.neg Q)) w) x))))
          (K.mul (K.mul N N) (K.mul (K.add (K.mul (K.add K.one (K.neg Q)) w) (K.neg (K.mul u u))) x)))
        (K.mul x (K.add (K.mul (K.mul N u) (K.mul N u)) (K.neg K.one)))) (by lib_ring) (by rw [z]; lib_ring)
    have cX : O.le (cc K Q M m) (K.mul (cN K (n + 2)) (K.mul (cN K 4) (K.mul (cN K n) (cN K n)))) :=
      O.le_trans _ _ _ ub (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _
        (Nat.le_trans (Nat.succ_le_succ hn1) (Nat.add_le_add_right kN 2))) (cnn 0))
        (N0CellC.mul_le_l K O _ _ _ (c (n + 2)) c0B))
    have εX : O.le (K.mul (pwR K h (11 * n)) (K.mul (cN K (n + 2)) (K.mul (cN K 4) (K.mul (cN K n) (cN K n))))) D := by
      have g : n + 2 ≤ 2 * n := by
        rw [show 2 * n = n + n by lib_nat]
        exact Nat.add_le_add_left (Nat.le_trans (by decide) n64) n
      have P := GaussMom.cN_mono K O h1 _ _ g
      rw [SU2CharExp.cN_mul K 2 n] at P
      have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hh (O.mul_nonneg _ _ hh hh)) pe.1) (UVRec.to_sub K O _ _ S)
      have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) (c 2)) (O.mul_nonneg _ _ (c n) (c n))) (O.mul_nonneg _ _ vn pe.1)) (UVRec.to_sub K O _ _ P)
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a b) ?_
      rw [eε, ← hDD, e64, e4]
      generalize cN K (n + 2) = p
      generalize cN K 2 = a at h2
      generalize pwR K h n = v
      generalize pwR K h (10 * n) = e
      generalize cN K n = N
      have z : K.mul (K.mul (K.mul (K.mul a (K.mul a a)) (K.mul N (K.mul N N))) (K.mul v e))
          (K.add (K.mul (K.mul a h) (K.mul (K.mul a h) (K.mul a h))) (K.neg K.one)) = K.zero := by rw [h2]; lib_ring
      refine Eq.trans (b := K.add (K.add (K.mul (K.mul (K.mul h (K.mul h h)) e) (K.add (K.mul u u) (K.neg (K.mul (K.mul (K.mul (K.mul a (K.mul a a)) (K.mul a (K.mul a a))) (K.mul N (K.mul N N))) v))))
          (K.mul (K.mul (K.mul (K.mul a a) (K.mul N N)) (K.mul v e)) (K.add (K.mul a N) (K.neg p))))
        (K.mul (K.mul (K.mul (K.mul a (K.mul a a)) (K.mul N (K.mul N N))) (K.mul v e)) (K.add (K.mul (K.mul a h) (K.mul (K.mul a h) (K.mul a h))) (K.neg K.one)))) (by lib_ring) (by rw [z]; lib_ring)
    exact row_low' K O h1 h10 Q D _ _ hQp hQ1 M m hε.1 cX εX (cnn m) mg

end HeatExp

#print axioms HeatExp.nat_exp
#print axioms HeatExp.cc_low
#print axioms HeatExp.pw_low
#print axioms HeatExp.row_exp
