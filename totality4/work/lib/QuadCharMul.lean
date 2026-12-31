/-
  lib/QuadCharMul.lean — T46 shared library, cycle 323 (G9-1): multiplicativity and sums of the integer-valued χ.

  Finite-field data, q − 1 = 2h:
    chi_mul      χ(xy) = χ(x) χ(y)
    chi_sq       y ≠ 0 ⇒ χ(y²) = 1
    chi_sum      Σ_x χ(x) = 0          (#{x^h = 1} = h = #{x^h = −1}, RootsCount)
  Lean 4 core only, no axioms.
-/
import lib.QuadCharFF
import lib.RootsCount

namespace LibQuadCharMul
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hn in
/-- For nonzero x, χ(x) is the sign of x^h. -/
theorem chi_val (x : R) (hx : x ≠ K.zero) :
    (pw K x h = K.one ∧ chi K h x = 1) ∨ (pw K x h = K.neg K.one ∧ chi K h x = -1) := by
  unfold chi; rw [decide_eq_false hx]
  cases euler_pm K hK h10 n hfer h hn x hx with
  | inl e => left; rw [decide_eq_true e]; exact ⟨e, rfl⟩
  | inr e =>
    right
    have hne : pw K x h ≠ K.one := fun e' => LibEulerFF2.neg_ne_one K hK h10 els hd hall n hlen hfer h hn (e.symm.trans e')
    rw [decide_eq_false hne]; exact ⟨e, rfl⟩

include hK h10 hd hall hlen hfer hn in
/-- **χ(xy) = χ(x)χ(y).** -/
theorem chi_mul (x y : R) : chi K h (K.mul x y) = chi K h x * chi K h y := by
  by_cases hx : x = K.zero
  · have : K.mul x y = K.zero := by rw [hx]; lib_ring
    unfold chi; rw [this, decide_eq_true rfl, decide_eq_true hx]
    cases decide (y = K.zero) <;> cases decide (pw K y h = K.one) <;> rfl
  by_cases hy : y = K.zero
  · have : K.mul x y = K.zero := by rw [hy]; lib_ring
    unfold chi; rw [this, decide_eq_true rfl, decide_eq_true hy]
    cases decide (x = K.zero) <;> cases decide (pw K x h = K.one) <;> rfl
  have hxy : K.mul x y ≠ K.zero := LibNoZD.mul_ne K hK hx hy
  have hp : pw K (K.mul x y) h = K.mul (pw K x h) (pw K y h) := LibCentralBinom2.pw_mul K x y h
  have c1 : ∀ z, z ≠ K.zero → pw K z h = K.one → chi K h z = 1 := fun z hz e => by
    unfold chi; rw [decide_eq_false hz, decide_eq_true e]; rfl
  have cm : ∀ z, z ≠ K.zero → pw K z h = K.neg K.one → chi K h z = -1 := fun z hz e => by
    have hne : pw K z h ≠ K.one := fun e' => LibEulerFF2.neg_ne_one K hK h10 els hd hall n hlen hfer h hn (e.symm.trans e')
    unfold chi; rw [decide_eq_false hz, decide_eq_false hne]; rfl
  rcases chi_val K hK h10 els hd hall n hlen hfer h hn x hx with ⟨ex, cx⟩ | ⟨ex, cx⟩ <;>
  rcases chi_val K hK h10 els hd hall n hlen hfer h hn y hy with ⟨ey, cy⟩ | ⟨ey, cy⟩
  · rw [cx, cy, c1 _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl
  · rw [cx, cy, cm _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl
  · rw [cx, cy, cm _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl
  · rw [cx, cy, c1 _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl

include hfer hn in
theorem chi_sq (y : R) (hy : y ≠ K.zero) (hK : NoZD K) : chi K h (K.mul y y) = 1 := by
  have hyy : K.mul y y ≠ K.zero := LibNoZD.mul_ne K hK hy hy
  unfold chi; rw [decide_eq_false hyy, decide_eq_true (euler_sq K n hfer h hn y hy)]; rfl

def indI (b : Bool) : Int := cond b 1 0

theorem sum_indI (p : R → Bool) : ∀ l : List R, sum (toSemi LibInt.intR) (fun x => indI (p x)) l = Int.ofNat (filt p l).length
  | [] => rfl
  | a :: l => by
    show Int.add (indI (p a)) (sum (toSemi LibInt.intR) (fun x => indI (p x)) l) = Int.ofNat (filt p (a :: l)).length
    rw [sum_indI p l]
    show _ = Int.ofNat (cond (p a) (a :: filt p l) (filt p l)).length
    cases p a
    · show LibInt.intR.add LibInt.intR.zero (Int.ofNat (filt p l).length) = Int.ofNat (filt p l).length
      exact LibInt.intR.zero_add _
    · show Int.add 1 (Int.ofNat (filt p l).length) = Int.ofNat ((filt p l).length + 1)
      show Int.ofNat (1 + (filt p l).length) = _; rw [Nat.add_comm]

include hK h10 hd hall hlen hfer hn in
/-- **Σ_x χ(x) = 0.** -/
theorem chi_sum : sum (toSemi LibInt.intR) (fun x => chi K h x) els = 0 := by
  have hh : 1 ≤ h := by
    cases h with
    | zero => exact absurd hn (fun e => Nat.noConfusion e)
    | succ h' => exact Nat.succ_le_succ (Nat.zero_le h')
  obtain ⟨h', eh⟩ := LibNatSub.le_ex hh
  have p0 : pw K K.zero h ≠ K.one := fun e => h10 (by
    rw [← e, eh, show 1 + h' = h' + 1 by lib_nat]
    show K.mul (pw K K.zero h') K.zero = K.zero; lib_ring)
  have pt : ∀ x, chi K h x = Int.add (Int.add (indI (decide (pw K x h = K.one))) (indI (decide (pw K x h = K.one))))
      (Int.neg (indI (!decide (x = K.zero)))) := by
    intro x
    by_cases hx : x = K.zero
    · rw [hx]; unfold chi; rw [decide_eq_true rfl, decide_eq_false p0]; rfl
    · rcases chi_val K hK h10 els hd hall n hlen hfer h hn x hx with ⟨ex, cx⟩ | ⟨ex, cx⟩
      · rw [cx, decide_eq_true ex, decide_eq_false hx]; rfl
      · have hne : pw K x h ≠ K.one := fun e' => LibEulerFF2.neg_ne_one K hK h10 els hd hall n hlen hfer h hn (ex.symm.trans e')
        rw [cx, decide_eq_false hne, decide_eq_false hx]; rfl
  rw [sum_ext (toSemi LibInt.intR) _ _ pt]
  have sadd : ∀ (f g : R → Int), sum (toSemi LibInt.intR) (fun x => Int.add (f x) (g x)) els
      = Int.add (sum (toSemi LibInt.intR) f els) (sum (toSemi LibInt.intR) g els) := fun f g => sum_add (toSemi LibInt.intR) f g els
  have sneg : ∀ (f : R → Int), sum (toSemi LibInt.intR) (fun x => Int.neg (f x)) els = Int.neg (sum (toSemi LibInt.intR) f els) :=
    fun f => sum_neg LibInt.intR f els
  rw [sadd, sadd, sneg]
  rw [sum_indI, sum_indI]
  have hA : (filt (fun x => decide (pw K x h = K.one)) els).length = h := by
    have := LibRootsCount.roots_count K hK h10 els hd hall n hlen hfer 1 h' (by rw [hn, eh]; lib_nat)
    rw [eh, show 1 + h' = h' + 1 by lib_nat]; exact this
  have hB : (filt (fun x => !decide (x = K.zero)) els).length = n + 1 := len_units K els hd hall n hlen
  rw [hA, hB, hn]
  show Int.add (Int.add (Int.ofNat h) (Int.ofNat h)) (Int.neg (Int.ofNat (2 * h))) = 0
  rw [show 2 * h = h + h by lib_nat]
  show Int.add (Int.ofNat (h + h)) (Int.neg (Int.ofNat (h + h))) = 0
  exact LibInt.intR.add_neg _

end LibQuadCharMul

#print axioms LibQuadCharMul.chi_val
#print axioms LibQuadCharMul.chi_mul
#print axioms LibQuadCharMul.chi_sq
#print axioms LibQuadCharMul.chi_sum

#print axioms LibQuadCharMul.sum_indI
