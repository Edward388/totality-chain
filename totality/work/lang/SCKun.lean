/-
  lang/SCKun — SC_MAP step S4, the linear-algebra core: the action of a correspondence through its Künneth
  matrix, and composition as a matrix product.
  Cohomology classes are coordinate vectors v : ℕ → R on a basis of size n; a correspondence Γ from X to Y is
  given by its Künneth matrix κ (cl Γ = Σ κ_(a,b) e_a ⊗ f_b) and acts by pairing with the X-factor through the
  Poincaré matrix P_X of X:
      act n P κ v = (v · P) · κ        (row vector times matrices: Γ_* v = Σ_(a,b) κ_(a,b) ⟨v, e_a⟩ f_b)
  If the composite Γ ∘ Γ' (Γ' : X → Y, Γ : Y → Z) has Künneth matrix κ' · P_Y · κ (the formula
  p13_*(p12^* cl Γ' ∪ p23^* cl Γ) in Künneth coordinates, which needs the Weil cohomology of X × Y × Z, found/Mot107–110),
  then its action is the composite of the actions:
      act n_X P_X (κ' P_Y κ) = act n_Y P_Y κ ∘ act n_X P_X κ'                                (act_comp)
  Bases and signs: κ is written in the standard (not the Poincaré-dual) bases e_a ⊗ f_b, and the duality enters only
  through P_(a',a) = tr(e_a' ∪ e_a) (left factor first); with the Koszul rule (x ⊗ y)(x' ⊗ y') = (−1)^(deg y · deg x') xx' ⊗ yy'
  every sign in p13_*(p12^* cl Γ' ∪ p23^* cl Γ) has a factor 1 or a top class (even degree), so no (−1)^(deg a · deg b)
  appears in this convention; in the dual-basis convention (Kleiman) those signs must be put into κ. That the composite
  has Künneth matrix κ' P_Y κ is not proved here ([M] step); act_comp only says what follows from it, for any matrices.
    vm n v A           (v · A) k = Σ_(j<n) v j · A j k
    mm n A B           (A · B) i k = Σ_(j<n) A i j · B j k
    vm_mm              v · (A · B) = (v · A) · B
    act, act_comp
  Lean 4 core plus lib/Sum (any commutative semiring); proofs by hand, no axioms.
-/
import lib.Sum

namespace SCKun

open LibSemi LibSum

variable {R : Type} (K : CSemi R)

/-- row vector times matrix: (v · A) k = Σ_(j<n) v j · A j k. -/
def vm (n : Nat) (v : Nat → R) (A : Nat → Nat → R) : Nat → R :=
  fun k => sum K (fun j => K.mul (v j) (A j k)) (rng n)

/-- matrix product: (A · B) i k = Σ_(j<n) A i j · B j k. -/
def mm (n : Nat) (A B : Nat → Nat → R) : Nat → Nat → R :=
  fun i k => sum K (fun j => K.mul (A i j) (B j k)) (rng n)

/-- **associativity**: v · (A · B) = (v · A) · B. -/
theorem vm_mm (n m : Nat) (v : Nat → R) (A B : Nat → Nat → R) (k : Nat) :
    vm K n v (mm K m A B) k = vm K m (vm K n v A) B k := by
  show sum K (fun j => K.mul (v j) (sum K (fun l => K.mul (A j l) (B l k)) (rng m))) (rng n)
    = sum K (fun l => K.mul (sum K (fun j => K.mul (v j) (A j l)) (rng n)) (B l k)) (rng m)
  rw [sum_ext K (fun j => K.mul (v j) (sum K (fun l => K.mul (A j l) (B l k)) (rng m)))
      (fun j => sum K (fun l => K.mul (K.mul (v j) (A j l)) (B l k)) (rng m))
      (fun j => by
        rw [mul_sum]
        exact sum_ext K _ _ (fun l => (K.mul_assoc _ _ _).symm) (rng m)) (rng n)]
  rw [sum_swap K (fun j l => K.mul (K.mul (v j) (A j l)) (B l k)) (rng m) (rng n)]
  exact sum_ext K _ _ (fun l => (sum_mul K (B l k) (fun j => K.mul (v j) (A j l)) (rng n)).symm) (rng m)

/-- the action of a correspondence with Künneth matrix κ: Γ_* v = (v · P) · κ. -/
def act (n : Nat) (P κ : Nat → Nat → R) (v : Nat → R) : Nat → R :=
  vm K n (vm K n v P) κ

/-- **composition of correspondences is the matrix product**: the composite with Künneth matrix κ' · P_Y · κ
  acts as the composite of the actions. -/
theorem act_comp (nX nY : Nat) (PX PY κ' κ : Nat → Nat → R) (v : Nat → R) (k : Nat) :
    act K nX PX (mm K nY (mm K nY κ' PY) κ) v k = act K nY PY κ (act K nX PX κ' v) k := by
  show vm K nX (vm K nX v PX) (mm K nY (mm K nY κ' PY) κ) k
    = vm K nY (vm K nY (vm K nX (vm K nX v PX) κ') PY) κ k
  rw [vm_mm]
  show sum K (fun l => K.mul (vm K nX (vm K nX v PX) (mm K nY κ' PY) l) (κ l k)) (rng nY)
    = sum K (fun l => K.mul (vm K nY (vm K nX (vm K nX v PX) κ') PY l) (κ l k)) (rng nY)
  exact sum_ext K _ _ (fun l => by rw [vm_mm]) (rng nY)

end SCKun

#print axioms SCKun.vm
#print axioms SCKun.mm
#print axioms SCKun.vm_mm
#print axioms SCKun.act
#print axioms SCKun.act_comp
