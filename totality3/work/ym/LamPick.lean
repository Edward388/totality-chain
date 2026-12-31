/-
  ym/LamPick — T45, CL1-b3 (Band0, region of BandP, step 47m-15fo): **squares of rational numbers near a number, and integer roots**.
    isq     the integer square root
    nroot   the integer root of any order
    root    1 ≤ x: a natural number E ≥ 1 with E^r ≤ x ≤ (E + 1)^r
    near    **x > 0 and η > 0: s = a / N with s² ≤ x ≤ s² + η**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatPow
import ym.LossBox
import ym.GridAll
import ym.CorrAny
import ym.CutSharp

namespace LamPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open YMChain (Pos)
open SU2Char (cN)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)

theorem isq : ∀ X : Nat, ∃ a, a * a ≤ X ∧ X + 1 ≤ (a + 1) * (a + 1)
  | 0 => ⟨0, Nat.le_refl _, Nat.le_refl _⟩
  | X + 1 => by
    obtain ⟨a, h1, h2⟩ := isq X
    cases Nat.lt_or_ge (X + 1) ((a + 1) * (a + 1)) with
    | inl h => exact ⟨a, Nat.le_trans h1 (Nat.le_succ X), h⟩
    | inr h =>
      refine ⟨a + 1, h, Nat.le_trans (Nat.succ_le_succ h2) ?_⟩
      refine Nat.le_trans (Nat.le_add_right _ (a + a + 2)) (Nat.le_of_eq ?_)
      lib_nat

theorem pw_mono (a b : Nat) (h : a ≤ b) : ∀ r, a ^ r ≤ b ^ r
  | 0 => Nat.le_refl _
  | r + 1 => Nat.mul_le_mul (pw_mono a b h r) h

theorem pw_lt (a : Nat) (r : Nat) : (a + 1) ^ (r + 1) + 1 ≤ (a + 1 + 1) ^ (r + 1) := by
  have h := pw_mono (a + 1) (a + 1 + 1) (Nat.le_succ _) r
  have p := WidNum.pos (a + 1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) r
  show (a + 1) ^ r * (a + 1) + 1 ≤ (a + 1 + 1) ^ r * (a + 1 + 1)
  generalize (a + 1) ^ r = u at h
  generalize (a + 1 + 1) ^ r = v at h p ⊢
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul h (Nat.le_refl (a + 1))) p) (Nat.le_of_eq ?_)
  lib_nat

/-- **the integer root** -/
theorem nroot (r : Nat) : ∀ B : Nat, ∃ E, 1 ≤ E ∧ E ^ (r + 1) ≤ B + 1 ∧ B + 1 + 1 ≤ (E + 1) ^ (r + 1)
  | 0 => ⟨1, Nat.le_refl _, by
      have e : ∀ k, 1 ^ k = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          show 1 ^ k * 1 = 1
          rw [ih]
      rw [e]
      exact Nat.le_refl _, by
      show 2 ≤ (1 + 1) ^ r * 2
      exact Nat.mul_le_mul (WidNum.pos (1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) r) (Nat.le_refl 2)⟩
  | B + 1 => by
    obtain ⟨E, h0, h1, h2⟩ := nroot r B
    cases Nat.lt_or_ge (B + 1 + 1) ((E + 1) ^ (r + 1)) with
    | inl h => exact ⟨E, h0, Nat.le_trans h1 (Nat.le_succ _), h⟩
    | inr h => exact ⟨E + 1, Nat.succ_le_succ (Nat.zero_le _), h, Nat.le_trans (Nat.succ_le_succ h2) (pw_lt E r)⟩

/-- **the integer root of a rational number** -/
theorem root (r : Nat) (x : Q) (h : ratO.le ratR.one x) : ∃ E, 1 ≤ E ∧ ratO.le (cN ratR (E ^ (r + 1))) x ∧ ratO.le x (cN ratR ((E + 1) ^ (r + 1))) := by
  obtain ⟨B, b1, h1, h2⟩ := LossBox.flo_ex x h
  cases B with
  | zero => exact absurd b1 (Nat.not_succ_le_zero 0)
  | succ B =>
    obtain ⟨E, e0, e1, e2⟩ := nroot r B
    exact ⟨E, e0, ratO.le_trans _ _ _ (RatPick.cmo e1) h1, ratO.le_trans _ _ _ h2 (RatPick.cmo e2)⟩

/-- **a square of a rational number near a number** -/
theorem near (x η : Q) (hx : Pos ratR ratO x) (hη : Pos ratR ratO η) :
    ∃ (N a : Nat) (s : Q), 1 ≤ N ∧ 1 ≤ a ∧ ratO.le ratR.zero s ∧ ratR.mul s (cN ratR N) = cN ratR a ∧ ratO.le (ratR.mul s s) x ∧ ratO.le x (ratR.add (ratR.mul s s) η) := by
  obtain ⟨c0, hc0⟩ := CutSharp.arch x
  have hc : ratO.le x (ratR.mul (cN ratR (c0 + 1)) (cN ratR (c0 + 1))) := by
    rw [← cm]
    refine ratO.le_trans _ _ _ hc0 (RatPick.cmo (Nat.le_trans (Nat.le_succ c0) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl (c0 + 1)) (Nat.succ_le_succ (Nat.zero_le c0))))))
  generalize c0 + 1 = c at hc
  obtain ⟨n1, n1', h1⟩ := GridAll.ar (cN ratR (c + c + 1)) η hη
  obtain ⟨n2, n2', h2⟩ := GridAll.ar ratR.one x hx
  have N1 : 1 ≤ n1 * n2 := Nat.le_trans (Nat.le_of_eq rfl) (Nat.mul_le_mul n1' n2')
  have k1 : ratO.le (cN ratR (c + c + 1)) (ratR.mul (cN ratR (n1 * n2)) η) := ratO.le_trans _ _ _ h1 (mm _ _ _ _ (cn _) hη.1 (RatPick.cmo (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl n1) n2'))) (ratO.le_refl _))
  have k2 : ratO.le ratR.one (ratR.mul (cN ratR (n1 * n2)) x) := ratO.le_trans _ _ _ h2 (mm _ _ _ _ (cn _) hx.1 (RatPick.cmo (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul n1' (Nat.le_refl n2)))) (ratO.le_refl _))
  generalize n1 * n2 = N at N1 k1 k2
  have c1 := RatPick.one_c N1
  have k3 : ratO.le ratR.one (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) x) := by
    refine of_cert ratR ratO _ _ _ (an (sb k2) (mn (ratO.le_trans _ _ _ o1 k2) (sb c1))) ?_
    generalize cN ratR N = n
    lib_ring
  obtain ⟨B, b1, h3, h4⟩ := LossBox.flo_ex _ k3
  obtain ⟨a, a1, a2⟩ := isq B
  have a0 : 1 ≤ a := by
    cases a with
    | zero => exact absurd (Nat.le_trans (Nat.succ_le_succ b1) a2) (Nat.not_succ_le_self 1)
    | succ a => exact Nat.succ_le_succ (Nat.zero_le _)
  have g1 := ratO.le_trans _ _ _ (RatPick.cmo a1) h3
  have g2 := ratO.le_trans _ _ _ h4 (RatPick.cmo a2)
  rw [cm] at g1 g2
  rw [SU2Char.cN_add ratR a 1, show cN ratR 1 = ratR.one from by decide] at g2
  rw [SU2Char.cN_add ratR (c + c) 1, SU2Char.cN_add ratR c c, show cN ratR 1 = ratR.one from by decide] at k1
  obtain ⟨j, j0⟩ := RatPick.inv N N1
  generalize invQ (cN ratR N) = i at j j0
  have aN : ratO.le (cN ratR a) (ratR.mul (cN ratR c) (cN ratR N)) := by
    refine CorrAny.of_sq _ _ (mn (cn _) (cn _)) (ratO.le_trans _ _ _ g1 ?_)
    refine of_cert ratR ratO _ _ _ (mn (mn (cn N) (cn N)) (sb hc)) ?_
    generalize cN ratR N = n
    generalize cN ratR c = c'
    lib_ring
  have a0' := cn a
  have U : ratR.mul (cN ratR N) i = ratR.one := j
  refine ⟨N, a, ratR.mul (cN ratR a) i, N1, a0, mn a0' j0, ?_, ?_, ?_⟩
  · refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR N) i) (cN ratR a)) ?_ (by rw [U, ratR.one_mul])
    generalize cN ratR a = A
    generalize cN ratR N = n
    lib_ring
  · refine of_cert ratR ratO _ _ _ (mn (mn j0 j0) (sb g1)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (cN ratR N) i) (ratR.mul (cN ratR N) i)) x) (ratR.neg (ratR.mul (ratR.mul (cN ratR a) i) (ratR.mul (cN ratR a) i)))) (by rw [U, ratR.one_mul, ratR.one_mul]) ?_
    generalize cN ratR a = A
    generalize cN ratR N = n
    lib_ring
  · refine of_cert ratR ratO _ _ _ (an (an (mn (mn j0 j0) (sb g2)) (mn (mn (an o1 o1) (mn j0 j0)) (sb aN))) (an (mn j0 (sb k1)) (mn (mn j0 j0) (sb c1)))) ?_
    refine Eq.trans (b := (ratR.add (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.add (cN ratR a) ratR.one) (ratR.add (cN ratR a) ratR.one)) (ratR.mul i i)) (ratR.neg (ratR.mul x (ratR.mul (ratR.mul (cN ratR N) i) (ratR.mul (cN ratR N) i))))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (cN ratR c) (ratR.mul (ratR.mul (cN ratR N) i) i)) (ratR.neg (ratR.mul (cN ratR a) (ratR.mul i i)))))) (ratR.add (ratR.add (ratR.mul (ratR.mul (cN ratR N) i) η) (ratR.neg (ratR.mul (ratR.add (ratR.add (cN ratR c) (cN ratR c)) ratR.one) i))) (ratR.add (ratR.mul i (ratR.mul (cN ratR N) i)) (ratR.neg (ratR.mul i i)))))) ?_ ?_
    · rw [U]
      generalize cN ratR a = A
      generalize cN ratR c = C
      lib_ring
    · generalize cN ratR a = A
      generalize cN ratR c = C
      generalize cN ratR N = n
      lib_ring

end LamPick
#print axioms LamPick.isq
#print axioms LamPick.pw_mono
#print axioms LamPick.pw_lt
#print axioms LamPick.nroot
#print axioms LamPick.root
#print axioms LamPick.near
