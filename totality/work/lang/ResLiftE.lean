/-
  lang/ResLiftE — lang/ResLift with the kernel given as an existence statement (TowerExists step T1): for
  S = ℤ[y] the quotient by ℓ is known only through ∃ (IrrEx.redI_spec, FpPoly.cong_of_mk), so the lifted Bezout
  relation is stated with ∃ D T. This suffices for TowerExists, which is a proposition.
    RedMap               φ (ring map laws), σ (section), m, H, ker_ex: φ x = 0 ⇒ ∃ d t, x = m d + H t
    coef_map, map_sec, map_mulR       as in ResLift
    kerL_ex              a list with coefficients in ker φ is m D + H T for some D, T (coefficientwise)
    lift_bezout_ex       a φ(G1) + b φ(G2) = 1 over F  ⇒  ∃ D T, σ(a) G1 + σ(b) G2 = 1 + m D + H T in polRing over S
  Lean 4 core plus lang/ResLift; proofs by hand (lib_ring), no axioms.
-/
import lang.ResLift

namespace ResLiftE

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal add_congr neg_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul mk_scal)
open ResLift (lift_alg mk_neg)

/-- a reduction map with a section and a kernel described by existence. -/
structure RedMap {S F : Type} (K : CRing S) (K' : CRing F) where
  φ : S → F
  map_add : ∀ x y, φ (K.add x y) = K'.add (φ x) (φ y)
  map_mul : ∀ x y, φ (K.mul x y) = K'.mul (φ x) (φ y)
  map_neg : ∀ x, φ (K.neg x) = K'.neg (φ x)
  map_zero : φ K.zero = K'.zero
  map_one : φ K.one = K'.one
  σ : F → S
  sec : ∀ y, φ (σ y) = y
  m : S
  H : S
  ker_ex : ∀ x, φ x = K'.zero → Exists fun d : S => Exists fun t : S => x = K.add (K.mul m d) (K.mul H t)

section
variable {S F : Type} (K : CRing S) (K' : CRing F) (Φ : RedMap K K')

theorem coef_map : ∀ (l : List S) (i : Nat), coef K' (l.map Φ.φ) i = Φ.φ (coef K l i)
  | [], _ => Φ.map_zero.symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_map l i

theorem map_sec : ∀ a : List F, (a.map Φ.σ).map Φ.φ = a
  | [] => rfl
  | y :: a => by
    show Φ.φ (Φ.σ y) :: (a.map Φ.σ).map Φ.φ = y :: a
    rw [Φ.sec, map_sec a]

theorem map_mulR (q : List S) : ∀ (p : List S) (i : Nat),
    Φ.φ (coef K (mulR K p q) i) = coef K' (mulR K' (p.map Φ.φ) (q.map Φ.φ)) i
  | [], _ => Φ.map_zero
  | a :: p, i => by
    show Φ.φ (coef K (addR K (scal K a q) (K.zero :: mulR K p q)) i)
      = coef K' (addR K' (scal K' (Φ.φ a) (q.map Φ.φ)) (K'.zero :: mulR K' (p.map Φ.φ) (q.map Φ.φ))) i
    rw [coef_add, coef_add, coef_scal, coef_scal, Φ.map_add, Φ.map_mul, coef_map]
    cases i with
    | zero =>
      show K'.add _ (Φ.φ K.zero) = K'.add _ K'.zero
      rw [Φ.map_zero]
    | succ j =>
      show K'.add _ (Φ.φ (coef K (mulR K p q) j)) = K'.add _ (coef K' (mulR K' (p.map Φ.φ) (q.map Φ.φ)) j)
      rw [map_mulR q p j]

/-- **the kernel, coefficientwise, by existence**. -/
theorem kerL_ex : ∀ E : List S, (∀ i, Φ.φ (coef K E i) = K'.zero) →
    Exists fun D : List S => Exists fun T : List S => Ext K E (addR K (scal K Φ.m D) (scal K Φ.H T))
  | [], _ => ⟨[], [], fun _ => rfl⟩
  | x :: E, h =>
    match Φ.ker_ex x (h 0), kerL_ex E (fun k => h (k + 1)) with
    | ⟨d, t, hx⟩, ⟨D, T, hE⟩ => ⟨d :: D, t :: T, fun i => match i with
      | 0 => by
        show x = coef K (addR K (scal K Φ.m (d :: D)) (scal K Φ.H (t :: T))) 0
        rw [coef_add]
        exact hx
      | j + 1 => by
        show coef K E j = coef K (addR K (scal K Φ.m (d :: D)) (scal K Φ.H (t :: T))) (j + 1)
        rw [coef_add]
        have u := hE j
        rw [coef_add] at u
        exact u⟩

variable (Z : ZTest K)

/-- **the lifted Bezout relation** (kernel by existence). -/
theorem lift_bezout_ex (a b : List F) (G1 G2 : List S)
    (hB : Ext K' (addR K' (mulR K' a (G1.map Φ.φ)) (mulR K' b (G2.map Φ.φ))) [K'.one]) :
    Exists fun D : List S => Exists fun T : List S =>
      (polRing K Z).add ((polRing K Z).mul (mk K Z (a.map Φ.σ)) (mk K Z G1))
          ((polRing K Z).mul (mk K Z (b.map Φ.σ)) (mk K Z G2))
        = (polRing K Z).add (polRing K Z).one ((polRing K Z).add
            ((polRing K Z).mul (mk K Z [Φ.m]) (mk K Z D)) ((polRing K Z).mul (mk K Z [Φ.H]) (mk K Z T))) := by
  have hz : ∀ i, Φ.φ (coef K (addR K (addR K (mulR K (a.map Φ.σ) G1) (mulR K (b.map Φ.σ) G2)) (negR K [K.one])) i)
      = K'.zero := fun i => by
    rw [coef_add, coef_add, coef_neg, Φ.map_add, Φ.map_add, Φ.map_neg, map_mulR K K' Φ G1, map_mulR K K' Φ G2,
      map_sec K K' Φ a, map_sec K K' Φ b, ← coef_add, hB i]
    have one1 : Φ.φ (coef K [K.one] i) = coef K' [K'.one] i := by
      cases i with
      | zero => exact Φ.map_one
      | succ j =>
        show Φ.φ K.zero = K'.zero
        exact Φ.map_zero
    rw [one1, K'.add_neg]
  obtain ⟨D, T, hk⟩ := kerL_ex K K' Φ _ hz
  refine ⟨D, T, ?_⟩
  apply lift_alg (polRing K Z)
  rw [← mk_scal, ← mk_scal, ← mk_add, ← mk_mul, ← mk_mul, ← mk_add,
    show (polRing K Z).one = mk K Z [K.one] from rfl, ← mk_neg, ← mk_add]
  exact mk_eq K Z _ _ hk

end

end ResLiftE

#print axioms ResLiftE.coef_map
#print axioms ResLiftE.map_sec
#print axioms ResLiftE.map_mulR
#print axioms ResLiftE.kerL_ex
#print axioms ResLiftE.lift_bezout_ex
