/-
  ym/CutOw — T45, CL1-b3 (Band0, region of BandP, step 47m-12n): the exchange of ym/OneWay from the exchange along classical paths, cell by cell.
  U is the cut kernel, V₁ the exponential of the energy where U is not cut and 0 elsewhere, U ≤ θ V₁ (ym/KerPt.v_up).
    pw_le    U^n ≤ θ^(n+1) V₁^n
    pw_z     if U(y, ·) = 0 then U^n(y, ·) = 0: a cell of points which are cut is no condition
    reach    if the paths of V₁ stay in the sets P_t then V₁^n(y, z) = 0 or z is in P_(n+1)
    ow       **OneWay.Ow for U and V with θ^(2 (a + 1)) ρ₀**, if every cell is cut or satisfies the inequality for V₁ with ρ₀ at the end points which are reached
  Lean 4 core only, no axioms.
-/
import ym.OneAv
import ym.TreeKer
import ym.ReachSwap

namespace CutOw

open YMChain UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open TreeKer (pe)
open ReachSwap (Rch)

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A)

theorem I_z (f : A → R) (h : ∀ x, f x = K.zero) : I K w l f = K.zero := by
  refine (I_cg K w l f (fun _ => K.mul K.zero K.zero) (fun x => (h x).trans (by lib_ring))).trans ?_
  rw [I_c]
  generalize I K w l (fun _ => K.zero) = a
  lib_ring

theorem pe_nn (θ : R) (h1 : O.le K.zero K.one) (t0 : O.le K.zero θ) : ∀ n, O.le K.zero (pe K θ n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ t0 (pe_nn θ h1 t0 n)

/-- **the powers of a smaller kernel** -/
theorem pw_le (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (U V1 : A → A → R) (θ : R) (t0 : O.le K.zero θ) (U0 : ∀ x y, O.le K.zero (U x y)) (V10 : ∀ x y, O.le K.zero (V1 x y))
    (h : ∀ x y, O.le (U x y) (K.mul θ (V1 x y))) : ∀ n x y, O.le (pow K w U l n x y) (K.mul (pe K θ (n + 1)) (pow K w V1 l n x y))
  | 0, x, y => O.le_trans _ _ _ (h x y) (R2aAbs.leq K O _ _ (by
      show K.mul θ (V1 x y) = K.mul (K.mul θ K.one) (V1 x y)
      lib_ring))
  | n + 1, x, y => by
    rw [PowSym.pow_s, PowSym.pow_s, ← I_c]
    refine I_mo K O w l w0 _ _ (fun z => ?_)
    have p := pw_le h1 w0 U V1 θ t0 U0 V10 h n z y
    have q := PathShift.pow_nn K O w V1 l w0 V10 n z y
    have e := pe_nn K O θ h1 t0 (n + 1)
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (U0 x z) (to_sub K O _ _ p)) (O.mul_nonneg _ _ (to_sub K O _ _ (h x z)) (O.mul_nonneg _ _ e q))) ?_
    show K.add (K.mul (K.mul θ (pe K θ (n + 1))) (K.mul (V1 x z) (pow K w V1 l n z y))) _ = _
    generalize pow K w V1 l n z y = x1
    generalize pow K w U l n z y = x2
    generalize pe K θ (n + 1) = x3
    generalize U x z = x4
    generalize V1 x z = x5
    lib_ring

/-- **a point where the kernel is cut** -/
theorem pw_z (U : A → A → R) (y : A) (h : ∀ z, U y z = K.zero) : ∀ n z, pow K w U l n y z = K.zero
  | 0, z => h z
  | n + 1, z => by
    rw [PowSym.pow_s]
    refine I_z K w l _ (fun x => ?_)
    rw [h x]
    generalize pow K w U l n x z = a
    lib_ring

/-- **the points reached** -/
theorem reach (V1 : A → A → R) (P : Nat → A → Prop) (r : Rch K V1 P) (dc : ∀ t x, P t x ∨ ¬ P t x) : ∀ n t y z, P t y → pow K w V1 l n y z = K.zero ∨ P (t + n + 1) z
  | 0, t, y, z, p => r t y z p
  | n + 1, t, y, z, p => by
    cases dc (t + (n + 1) + 1) z with
    | inl q => exact Or.inr q
    | inr q =>
      refine Or.inl ?_
      rw [PowSym.pow_s]
      refine I_z K w l _ (fun x => ?_)
      cases r t y x p with
      | inl e =>
        rw [e]
        generalize pow K w V1 l n x z = a
        lib_ring
      | inr g =>
        cases reach V1 P r dc n (t + 1) x z g with
        | inl e =>
          rw [e]
          generalize V1 y x = a
          lib_ring
        | inr g' =>
          rw [show t + 1 + n + 1 = t + (n + 1) + 1 by lib_nat] at g'
          exact absurd g' q

/-- **the exchange in the cells** -/
theorem ow (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (U V1 V : A → A → R) (θ ρ0 : R) (t0 : O.le K.zero θ) (r0 : O.le K.zero ρ0) (U0 : ∀ x y, O.le K.zero (U x y)) (V10 : ∀ x y, O.le K.zero (V1 x y)) (V0 : ∀ x y, O.le K.zero (V x y))
    (h : ∀ x y, O.le (U x y) (K.mul θ (V1 x y))) (a : Nat) (C : List (List A))
    (H : ∀ c, c ∈ C → (∀ y, y ∈ c → ∀ z, U y z = K.zero) ∨
      (∀ y, y ∈ c → ∀ y', y' ∈ c → ∀ z u, (pow K w V1 l a y z = K.zero ∨ pow K w V1 l a y' u = K.zero) ∨
        O.le (K.mul (pow K w V1 l a y z) (pow K w V1 l a y' u)) (K.mul ρ0 (K.mul (pow K w V l a y' z) (pow K w V l a y u))))) :
    OneWay.Ow K O C (pow K w U l a) (pow K w V l a) (K.mul (K.mul (pe K θ (a + 1)) (pe K θ (a + 1))) ρ0) := fun c hc y hy y' hy' z u => by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have P1 := PathShift.pow_nn K O w V1 l w0 V10
  have Pu := PathShift.pow_nn K O w U l w0 U0
  have e := pe_nn K O θ h1 t0 (a + 1)
  have ee := O.mul_nonneg _ _ e e
  have rhs := O.mul_nonneg _ _ (O.mul_nonneg _ _ ee r0) (O.mul_nonneg _ _ (Pn a y' z) (Pn a y u))
  cases H c hc with
  | inl g =>
    rw [pw_z K w l U y (g y hy) a z]
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ K.zero ?_) rhs
    generalize pow K w U l a y' u = x
    lib_ring
  | inr g =>
    have q : O.le (K.mul (pow K w V1 l a y z) (pow K w V1 l a y' u)) (K.mul ρ0 (K.mul (pow K w V l a y' z) (pow K w V l a y u))) := by
      cases g y hy y' hy' z u with
      | inr q => exact q
      | inl q =>
        refine O.le_trans _ _ _ (R2aAbs.leq K O _ K.zero ?_) (O.mul_nonneg _ _ r0 (O.mul_nonneg _ _ (Pn a y' z) (Pn a y u)))
        cases q with
        | inl q =>
          rw [q]
          generalize pow K w V1 l a y' u = x
          lib_ring
        | inr q =>
          rw [q]
          generalize pow K w V1 l a y z = x
          lib_ring
    have m := TwGroup.mul2 K O _ _ _ _ (Pu a y z) (Pu a y' u) (pw_le K O w l h1 w0 U V1 θ t0 U0 V10 h a y z) (pw_le K O w l h1 w0 U V1 θ t0 U0 V10 h a y' u)
    refine O.le_trans _ _ _ m (of_cert K O _ _ _ (O.mul_nonneg _ _ ee (to_sub K O _ _ q)) ?_)
    generalize pow K w V1 l a y z = x1
    generalize pow K w V1 l a y' u = x2
    generalize pow K w V l a y' z = x3
    generalize pow K w V l a y u = x4
    generalize pe K θ (a + 1) = x5
    lib_ring

end CutOw
#print axioms CutOw.I_z
#print axioms CutOw.pe_nn
#print axioms CutOw.pw_le
#print axioms CutOw.pw_z
#print axioms CutOw.reach
#print axioms CutOw.ow
