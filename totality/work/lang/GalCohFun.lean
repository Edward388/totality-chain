/-
  lang/GalCohFun — LGL Shimura step, piece E4 (functoriality): a Frobenius-equivariant additive map φ : M → M'
  (φ(x + y) = φ x + φ y, φ 0 = 0, φ ∘ F = F' ∘ φ) commutes with F^n (fpow_map), sends the cocycle c_m to c_(φ m)
  (cyc_map), every cocycle to a cocycle (cocycle_map), and fixed points (H^0) to fixed points (fixed_map).
    fpow_map, cyc_map, cocycle_map, fixed_map
  Lean 4 core plus lang/GalCohFrob; proofs by hand, no axioms.
-/
import lang.GalCohFrob

namespace GalCohFun

open DetChain LibRing GalCohFrob

section
variable {R S : Type} (K : CRing R) (L : CRing S)

theorem fpow_map (F : R → R) (F' : S → S) (φ : R → S) (hφF : ∀ x, φ (F x) = F' (φ x)) :
    ∀ n x, φ (Fpow F n x) = Fpow F' n (φ x)
  | 0, _ => rfl
  | n + 1, x => by
    show φ (F (Fpow F n x)) = F' (Fpow F' n (φ x))
    rw [hφF, fpow_map F F' φ hφF n x]

/-- **φ (c_m(n)) = c_(φ m)(n).** -/
theorem cyc_map (F : R → R) (F' : S → S) (φ : R → S) (hφa : ∀ x y, φ (K.add x y) = L.add (φ x) (φ y))
    (hφ0 : φ K.zero = L.zero) (hφF : ∀ x, φ (F x) = F' (φ x)) (m : R) : ∀ n, φ (cyc K F m n) = cyc L F' (φ m) n
  | 0 => hφ0
  | n + 1 => by
    show φ (K.add (cyc K F m n) (Fpow F n m)) = L.add (cyc L F' (φ m) n) (Fpow F' n (φ m))
    rw [hφa, cyc_map F F' φ hφa hφ0 hφF m n, fpow_map F F' φ hφF n m]

/-- **φ ∘ c is a cocycle when c is.** -/
theorem cocycle_map (F : R → R) (F' : S → S) (φ : R → S) (hφa : ∀ x y, φ (K.add x y) = L.add (φ x) (φ y))
    (hφF : ∀ x, φ (F x) = F' (φ x)) (c : Nat → R) (hc : Cocycle K F c) : Cocycle L F' (fun n => φ (c n)) :=
  fun a b => by
    show φ (c (a + b)) = L.add (φ (c a)) (Fpow F' a (φ (c b)))
    rw [hc a b, hφa, fpow_map F F' φ hφF a (c b)]

/-- **fixed points go to fixed points.** -/
theorem fixed_map (F : R → R) (F' : S → S) (φ : R → S) (hφF : ∀ x, φ (F x) = F' (φ x)) (x : R) (hx : F x = x) :
    F' (φ x) = φ x := by
  rw [← hφF, hx]

end

end GalCohFun

#print axioms GalCohFun.fpow_map
#print axioms GalCohFun.cyc_map
#print axioms GalCohFun.cocycle_map
#print axioms GalCohFun.fixed_map
