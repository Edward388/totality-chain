/-
  bsd/QCls.lean — T39 (goal G289e-6c): every rational point of E_n (n = 42486) with x(x − n)(x + n) ≠ 0 has a descent
  class supported on {−1, 2, 3, 73, 97}:  x = cls β₁·s²,  x − n = cls β₂·r²  with s, r ∈ Q nonzero.
    castQ i           the integer i as a rational number (normQ i 1)
    HasCls x β₁ β₂    the class statement above
    q_cls             OnE x y, x ≠ 0, x − n ≠ 0  ⇒  ∃ β₁ β₂, HasCls x β₁ β₂
  From QModel.q_model (x = X/t², X(X² − n²t⁴) = Y²) and ClsInt.cls_X, cls_Xm (X = cls β₁·U², X − nt² = cls β₂·V²).
  Lean 4 core plus bsd/QModel, bsd/ClsInt, lib/RatField.
-/
import bsd.QModel
import bsd.ClsInt
import lib.RatField

namespace QCls
open LibRat LibInt QModel

def castQ (i : Int) : Q := normQ i 1 (Nat.succ_pos 0)

/-- x = cls β₁·s², x − n = cls β₂·r² -/
def HasCls (x : Q) (s1 a1 b1 c1 d1 s2 a2 b2 c2 d2 : Bool) : Prop :=
  ∃ s r : Q, s ≠ zeroQ ∧ r ≠ zeroQ ∧
    x = ratR.mul (castQ (SqClass.cls s1 a1 b1 c1 d1)) (ratR.mul s s) ∧
    LibRing.sub ratR x nQ = ratR.mul (castQ (SqClass.cls s2 a2 b2 c2 d2)) (ratR.mul r r)

theorem normQ_ne_zero {U : Int} {t : Nat} (ht : 0 < t) (hU : U ≠ 0) : normQ U t ht ≠ zeroQ := by
  intro h
  have e := (normQ_eq_iff _ _ _ _ _ _).1 (h.trans zero_r)
  apply hU
  have e2 : U = U * Int.ofNat 1 := by lib_int
  rw [e2, e]; lib_int

theorem sub_sq (n X : Int) (t : Nat) :
    X - n * Int.ofNat (t * t) = X - n * (Int.ofNat t * Int.ofNat t) := by lib_int

theorem sub_sq1 (n X : Int) (t : Nat) :
    X * Int.ofNat 1 + -n * Int.ofNat (t * t) = X - n * (Int.ofNat t * Int.ofNat t) := by lib_int

theorem gen3 (n X T : Int) : X * (X * X - n * n * (T * T)) = X * ((X - n * T) * (X + n * T)) := by lib_int

/-- **The integral data of a rational point.** -/
theorem int_data (x y : Q) (h : OnE x y) (hx0 : x.num ≠ 0)
    (hxn : x.num - 42486 * Int.ofNat x.den ≠ 0) :
    ∃ t : Nat, ∃ Y u v U V : Int, ∃ s1 a1 b1 c1 d1 s2 a2 b2 c2 d2 : Bool,
      0 < t ∧ x.den = t * t ∧ u * x.num + v * Int.ofNat t = 1 ∧
      Y * Y = x.num * ((x.num - 42486 * (Int.ofNat t * Int.ofNat t)) * (x.num + 42486 * (Int.ofNat t * Int.ofNat t))) ∧
      x.num = SqClass.cls s1 a1 b1 c1 d1 * (U * U) ∧
      x.num - 42486 * (Int.ofNat t * Int.ofNat t) = SqClass.cls s2 a2 b2 c2 d2 * (V * V) ∧
      HasCls x s1 a1 b1 c1 d1 s2 a2 b2 c2 d2 := by
  obtain ⟨t, Y, hq, hY⟩ := q_model x y h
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
  have hY' : Y * Y = x.num * ((x.num - 42486 * (Int.ofNat t * Int.ofNat t)) * (x.num + 42486 * (Int.ofNat t * Int.ofNat t))) := by
    rw [hY, show Int.ofNat (t * t) = Int.ofNat t * Int.ofNat t by lib_int]
    exact gen3 42486 _ _
  obtain ⟨s1, a1, b1, c1, d1, U, hU⟩ := ClsInt.cls_X _ _ _ _ _ huv hY'
  obtain ⟨s2, a2, b2, c2, d2, V, hV⟩ := ClsInt.cls_Xm _ _ _ _ _ huv hY'
  refine ⟨t, Y, u, b, U, V, s1, a1, b1, c1, d1, s2, a2, b2, c2, d2, ht, hq, huv, hY', hU, hV, ?_⟩
  unfold HasCls
  refine ⟨normQ U t ht, normQ V t ht, ?_, ?_, ?_, ?_⟩
  · exact normQ_ne_zero ht (fun h0 => hx0 (by rw [hU, h0]; lib_int))
  · refine normQ_ne_zero ht (fun h0 => hxn ?_)
    have e : x.num - 42486 * Int.ofNat x.den = x.num - 42486 * (Int.ofNat t * Int.ofNat t) := by
      rw [hq]; exact sub_sq 42486 x.num t
    rw [e, hV, h0]; lib_int
  · calc x = normQ x.num x.den x.den_pos := self_norm x
      _ = normQ (SqClass.cls s1 a1 b1 c1 d1 * (U * U)) (1 * (t * t)) (mul_pos' (Nat.succ_pos 0) (mul_pos' ht ht)) :=
          (normQ_eq_iff _ _ _ _ _ _).2 (by rw [hq, hU]; lib_int)
      _ = ratR.mul (normQ (SqClass.cls s1 a1 b1 c1 d1) 1 (Nat.succ_pos 0)) (normQ (U * U) (t * t) (mul_pos' ht ht)) :=
          (rmul _ _ _ _ _ _).symm
      _ = ratR.mul (castQ (SqClass.cls s1 a1 b1 c1 d1)) (ratR.mul (normQ U t ht) (normQ U t ht)) :=
          congrArg (ratR.mul _) (rmul U U t t ht ht).symm
  · calc LibRing.sub ratR x nQ
        = normQ (x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') := e_n x
      _ = normQ (SqClass.cls s2 a2 b2 c2 d2 * (V * V)) (1 * (t * t)) (mul_pos' (Nat.succ_pos 0) (mul_pos' ht ht)) := by
          apply (normQ_eq_iff _ _ _ _ _ _).2
          have e : x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den = x.num - 42486 * (Int.ofNat t * Int.ofNat t) := by
            rw [hq]; exact sub_sq1 42486 x.num t
          rw [e, hV, hq]; lib_int
      _ = ratR.mul (normQ (SqClass.cls s2 a2 b2 c2 d2) 1 (Nat.succ_pos 0)) (normQ (V * V) (t * t) (mul_pos' ht ht)) :=
          (rmul _ _ _ _ _ _).symm
      _ = ratR.mul (castQ (SqClass.cls s2 a2 b2 c2 d2)) (ratR.mul (normQ V t ht) (normQ V t ht)) :=
          congrArg (ratR.mul _) (rmul V V t t ht ht).symm


theorem q_cls (x y : Q) (h : OnE x y) (hx0 : x.num ≠ 0)
    (hxn : x.num - 42486 * Int.ofNat x.den ≠ 0) :
    ∃ s1 a1 b1 c1 d1 s2 a2 b2 c2 d2 : Bool, HasCls x s1 a1 b1 c1 d1 s2 a2 b2 c2 d2 := by
  obtain ⟨_, _, _, _, _, _, s1, a1, b1, c1, d1, s2, a2, b2, c2, d2, _, _, _, _, _, _, hc⟩ := int_data x y h hx0 hxn
  exact ⟨s1, a1, b1, c1, d1, s2, a2, b2, c2, d2, hc⟩

end QCls

#print axioms QCls.normQ_ne_zero
#print axioms QCls.sub_sq
#print axioms QCls.sub_sq1
#print axioms QCls.gen3
#print axioms QCls.int_data
#print axioms QCls.q_cls
