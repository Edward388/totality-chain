/-
  bsd/IntDataN.lean — T39 (goal G289f-4h-5c): the integral data of a rational point of E_N (N natural) with classes over
  a prime list 2 :: qs (bsd/QCls.int_data is the case N = 42486): x = X/t², gcd(X, t) = 1 (Bezout u, v),
  Y² = X(X − Nt²)(X + Nt²), X = clsL s₁·U², X − Nt² = clsL s₂·V², and the class statement HCn.
  Lean 4 core plus bsd/QModelZ, bsd/ClsIntL, bsd/TransStepL.
-/
import bsd.QModelZ
import bsd.ClsIntL
import bsd.TransStepL

namespace IntDataN
open LibRat LibInt QModel QCls QModelN QModelZ SqUniqueL ClsIntL TransStepL

/-- **The integral data of a rational point of E_N, prime-list classes.** -/
theorem int_dataN (qs : List Nat) (hk : okL (2 :: qs) = true) (N : Nat) (hN : N * N ∣ prodSq (2 :: qs))
    (x y : Q) (h : OnEn (nz (Int.ofNat N)) x y) (hx0 : x.num ≠ 0)
    (hxn : x.num - Int.ofNat N * Int.ofNat x.den ≠ 0) :
    ∃ t : Nat, ∃ Y u v U V : Int, ∃ s1 s2 : Bool, ∃ b1 b2 : List Bool,
      0 < t ∧ x.den = t * t ∧ u * x.num + v * Int.ofNat t = 1 ∧
      Y * Y = x.num * ((x.num - Int.ofNat N * (Int.ofNat t * Int.ofNat t)) * (x.num + Int.ofNat N * (Int.ofNat t * Int.ofNat t))) ∧
      b1.length = (2 :: qs).length ∧ b2.length = (2 :: qs).length ∧
      x.num = clsL s1 (2 :: qs) b1 * (U * U) ∧
      x.num - Int.ofNat N * (Int.ofNat t * Int.ofNat t) = clsL s2 (2 :: qs) b2 * (V * V) ∧
      HCn (nz (Int.ofNat N)) (2 :: qs) x s1 b1 s2 b2 := by
  obtain ⟨t, Y, hq, hY⟩ := q_modelZ (Int.ofNat N) x y h
  have ht : 0 < t := by
    cases t with
    | zero => have h0 := x.den_pos; rw [hq] at h0; exact absurd h0 (Nat.lt_irrefl 0)
    | succ t' => exact Nat.succ_pos t'
  -- Bezout for (X, t)
  have hcop : ∀ d, d ∣ absN x.num → d ∣ t → d = 1 := fun d h1 h2 =>
    x.red d h1 (by rw [hq]; obtain ⟨k, hk⟩ := h2; exact ⟨k * t, by rw [hk]; lib_nat⟩)
  obtain ⟨a, b, hab⟩ := LibGcd.coprime_bezout hcop
  have hu : ∃ u : Int, u * x.num = a * Int.ofNat (absN x.num) := by
    cases IntModel.absN_pm x.num with
    | inl e => exact ⟨a, by rw [e]⟩
    | inr e => exact ⟨-a, by rw [e]; lib_int⟩
  obtain ⟨u, hu⟩ := hu
  have huv : u * x.num + b * Int.ofNat t = 1 := by rw [hu]; exact hab
  have hY' : Y * Y = x.num * ((x.num - Int.ofNat N * (Int.ofNat t * Int.ofNat t)) * (x.num + Int.ofNat N * (Int.ofNat t * Int.ofNat t))) := by
    rw [hY, show Int.ofNat (t * t) = Int.ofNat t * Int.ofNat t by lib_int]
    exact gen3 (Int.ofNat N) _ _
  obtain ⟨s1, b1, l1, U, hU⟩ := cls_XL (2 :: qs) hk N hN _ _ _ _ _ huv hY'
  obtain ⟨s2, b2, l2, V, hV⟩ := cls_XmL qs hk N hN _ _ _ _ _ huv hY'
  refine ⟨t, Y, u, b, U, V, s1, s2, b1, b2, ht, hq, huv, hY', l1, l2, hU, hV, ?_⟩
  unfold HCn
  refine ⟨normQ U t ht, normQ V t ht, ?_, ?_, ?_, ?_⟩
  · exact normQ_ne_zero ht (fun h0 => hx0 (by rw [hU, h0]; lib_int))
  · refine normQ_ne_zero ht (fun h0 => hxn ?_)
    have e : x.num - Int.ofNat N * Int.ofNat x.den = x.num - Int.ofNat N * (Int.ofNat t * Int.ofNat t) := by
      rw [hq]; exact sub_sq (Int.ofNat N) x.num t
    rw [e, hV, h0]; lib_int
  · calc x = normQ x.num x.den x.den_pos := self_norm x
      _ = normQ (clsL s1 (2 :: qs) b1 * (U * U)) (1 * (t * t)) (mul_pos' (Nat.succ_pos 0) (mul_pos' ht ht)) :=
          (normQ_eq_iff _ _ _ _ _ _).2 (by rw [hq, hU]; lib_int)
      _ = ratR.mul (normQ (clsL s1 (2 :: qs) b1) 1 (Nat.succ_pos 0)) (normQ (U * U) (t * t) (mul_pos' ht ht)) :=
          (rmul _ _ _ _ _ _).symm
      _ = ratR.mul (castQ (clsL s1 (2 :: qs) b1)) (ratR.mul (normQ U t ht) (normQ U t ht)) :=
          congrArg (ratR.mul _) (rmul U U t t ht ht).symm
  · calc LibRing.sub ratR x (nz (Int.ofNat N))
        = normQ (x.num * Int.ofNat 1 + -Int.ofNat N * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') := e_nz x (Int.ofNat N)
      _ = normQ (clsL s2 (2 :: qs) b2 * (V * V)) (1 * (t * t)) (mul_pos' (Nat.succ_pos 0) (mul_pos' ht ht)) := by
          apply (normQ_eq_iff _ _ _ _ _ _).2
          have e : x.num * Int.ofNat 1 + -Int.ofNat N * Int.ofNat x.den = x.num - Int.ofNat N * (Int.ofNat t * Int.ofNat t) := by
            rw [hq]; exact sub_sq1 (Int.ofNat N) x.num t
          rw [e, hV, hq]; lib_int
      _ = ratR.mul (normQ (clsL s2 (2 :: qs) b2) 1 (Nat.succ_pos 0)) (normQ (V * V) (t * t) (mul_pos' ht ht)) :=
          (rmul _ _ _ _ _ _).symm
      _ = ratR.mul (castQ (clsL s2 (2 :: qs) b2)) (ratR.mul (normQ V t ht) (normQ V t ht)) :=
          congrArg (ratR.mul _) (rmul V V t t ht ht).symm

end IntDataN

#print axioms IntDataN.int_dataN
