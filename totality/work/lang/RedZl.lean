/-
  lang/RedZl — reduction ℤ → 𝔽_ℓ (ℓ = m + 2, values in ZMod.Zp (m + 1)) as a ring map with the section
  x ↦ x.val and kernel ℓℤ, and its coefficientwise extension ℤ[y] → 𝔽_ℓ[y] on coefficient lists (TowerExists step
  T1, the reduction map of lang/ResLift for S = ℤ[y]). The residue is IrrEx.redI.
    φc                      c ↦ redI c
    rs, key                 c = redI c + ℓ t, and c = n + ℓ t ⇒ redI c = md n
    φc_add, φc_mul, φc_neg, φc_zero, φc_one      ring map laws (in ZMod.ring)
    φc_sec                  φc (x.val) = x
    φc_ker                  φc c = 0 ⇒ c = ℓ t for some t
    pm, coef_pm             the coefficientwise map ZP → List (Zp (m+1))
    pm_add, pm_neg, pm_mul  compatibility with addZ, negZ, mulZ (coefficientwise)
  Lean 4 core plus lang/FpPoly; proofs by hand (lib_int), no axioms.
-/
import lang.FpPoly
import lang.ResField

namespace RedZl

open NumField ZPDeg ZPRed
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal)

variable (m : Nat)

/-- the residue of an integer in 𝔽_ℓ. -/
def φc (c : Int) : ZMod.Zp (m + 1) := ⟨IrrEx.redI m c, IrrEx.redI_lt m c⟩

theorem rs (c : Int) : Exists fun t : Int => c = Int.ofNat (IrrEx.redI m c) + Int.ofNat (m + 1 + 1) * t :=
  match IrrEx.redI_spec m c with
  | ⟨t, ht⟩ => ⟨t, by rw [← ht]; lib_int⟩

theorem key (c : Int) (n : Nat) (t : Int) (h : c = Int.ofNat n + Int.ofNat (m + 1 + 1) * t) :
    IrrEx.redI m c = ZMod.md (m + 1) n :=
  FpPoly.red_congr m c (Int.ofNat n) t h

theorem φc_add (a b : Int) : φc m (a + b) = (ZMod.ring (m + 1)).add (φc m a) (φc m b) :=
  match rs m a, rs m b with
  | ⟨t1, h1⟩, ⟨t2, h2⟩ => Subtype.ext (key m (a + b) _ (t1 + t2) (by
      have e : a + b = (Int.ofNat (IrrEx.redI m a) + Int.ofNat (m + 1 + 1) * t1)
          + (Int.ofNat (IrrEx.redI m b) + Int.ofNat (m + 1 + 1) * t2) := by
        rw [← h1, ← h2]
      rw [e]
      show _ = Int.ofNat (IrrEx.redI m a) + Int.ofNat (IrrEx.redI m b) + Int.ofNat (m + 1 + 1) * (t1 + t2)
      lib_int))

theorem φc_mul (a b : Int) : φc m (a * b) = (ZMod.ring (m + 1)).mul (φc m a) (φc m b) :=
  match rs m a, rs m b with
  | ⟨t1, h1⟩, ⟨t2, h2⟩ => Subtype.ext (key m (a * b) _
      (Int.ofNat (IrrEx.redI m a) * t2 + t1 * Int.ofNat (IrrEx.redI m b) + Int.ofNat (m + 1 + 1) * t1 * t2) (by
      have e : a * b = (Int.ofNat (IrrEx.redI m a) + Int.ofNat (m + 1 + 1) * t1)
          * (Int.ofNat (IrrEx.redI m b) + Int.ofNat (m + 1 + 1) * t2) := by
        rw [← h1, ← h2]
      rw [e]
      show _ = Int.ofNat (IrrEx.redI m a) * Int.ofNat (IrrEx.redI m b) + Int.ofNat (m + 1 + 1)
        * (Int.ofNat (IrrEx.redI m a) * t2 + t1 * Int.ofNat (IrrEx.redI m b) + Int.ofNat (m + 1 + 1) * t1 * t2)
      lib_int))

theorem φc_neg (a : Int) : φc m (-a) = (ZMod.ring (m + 1)).neg (φc m a) :=
  match rs m a with
  | ⟨t1, h1⟩ => Subtype.ext (key m (-a) _ (-Int.ofNat (IrrEx.redI m a) - t1) (by
      have e : -a = -(Int.ofNat (IrrEx.redI m a) + Int.ofNat (m + 1 + 1) * t1) := by
        rw [← h1]
      rw [e]
      show _ = (Int.ofNat m + 1) * Int.ofNat (IrrEx.redI m a)
        + (Int.ofNat m + 1 + 1) * (-Int.ofNat (IrrEx.redI m a) - t1)
      show -(Int.ofNat (IrrEx.redI m a) + (Int.ofNat m + 1 + 1) * t1) = _
      lib_int))

theorem φc_zero : φc m 0 = (ZMod.ring (m + 1)).zero := rfl

theorem φc_one : φc m 1 = (ZMod.ring (m + 1)).one := rfl

/-- the section x ↦ x.val. -/
theorem φc_sec (x : ZMod.Zp (m + 1)) : φc m (Int.ofNat x.val) = x :=
  Subtype.ext (ZMod.md_small (m + 1) x.val x.property)

/-- the kernel is ℓℤ. -/
theorem φc_ker (c : Int) (h : φc m c = (ZMod.ring (m + 1)).zero) :
    Exists fun t : Int => c = Int.ofNat (m + 1 + 1) * t :=
  IrrEx.dvd_of_red m c (congrArg Subtype.val h)

/-- the coefficientwise reduction of an integer polynomial. -/
def pm (p : ZP) : List (ZMod.Zp (m + 1)) := p.map (φc m)

theorem coef_pm : ∀ (p : ZP) (i : Nat), coef (ZMod.ring (m + 1)) (pm m p) i = φc m (cf p i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: p, i + 1 => coef_pm p i

theorem pm_add (p q : ZP) : Ext (ZMod.ring (m + 1)) (pm m (addZ p q)) (addR (ZMod.ring (m + 1)) (pm m p) (pm m q)) :=
  fun i => by rw [coef_pm, coef_add, coef_pm, coef_pm, cf_addZ, φc_add]

theorem pm_neg (p : ZP) : Ext (ZMod.ring (m + 1)) (pm m (negZ p)) (negR (ZMod.ring (m + 1)) (pm m p)) :=
  fun i => by rw [coef_pm, coef_neg, coef_pm, cf_negZ, φc_neg]

theorem pm_mul (q : ZP) : ∀ p : ZP,
    Ext (ZMod.ring (m + 1)) (pm m (mulZ p q)) (mulR (ZMod.ring (m + 1)) (pm m p) (pm m q))
  | [] => fun i => coef_pm m [] i
  | a :: p => fun i => by
    show coef (ZMod.ring (m + 1)) (pm m (addZ (scZ a q) (0 :: mulZ p q))) i
      = coef (ZMod.ring (m + 1)) (addR (ZMod.ring (m + 1)) (scal (ZMod.ring (m + 1)) (φc m a) (pm m q))
          ((ZMod.ring (m + 1)).zero :: mulR (ZMod.ring (m + 1)) (pm m p) (pm m q))) i
    rw [coef_pm, cf_addZ, cf_scZ, φc_add, φc_mul, coef_add, coef_scal, coef_pm]
    cases i with
    | zero => rfl
    | succ j =>
      show (ZMod.ring (m + 1)).add _ (φc m (cf (mulZ p q) j))
        = (ZMod.ring (m + 1)).add _ (coef (ZMod.ring (m + 1)) (mulR (ZMod.ring (m + 1)) (pm m p) (pm m q)) j)
      rw [← coef_pm m (mulZ p q) j, pm_mul q p j]

end RedZl

#print axioms RedZl.rs
#print axioms RedZl.key
#print axioms RedZl.φc_add
#print axioms RedZl.φc_mul
#print axioms RedZl.φc_neg
#print axioms RedZl.φc_zero
#print axioms RedZl.φc_one
#print axioms RedZl.φc_sec
#print axioms RedZl.φc_ker
#print axioms RedZl.coef_pm
#print axioms RedZl.pm_add
#print axioms RedZl.pm_neg
#print axioms RedZl.pm_mul
