/-
  lang/SCBDef — SC_MAP step S11-B1: the standard conjecture B (Lefschetz type) on the level of correspondences
  acting on cohomology. Cohomology classes of X are coordinate vectors v : ℕ → R on a basis of size n of H^*(X);
  a correspondence acts through its Künneth matrix κ by SCKun.act n P κ (P the Poincaré matrix). The data
      CorrData: n, P, the Künneth matrices Alg of algebraic correspondences (with coefficients), the Lefschetz
                operator L, the degree predicate Deg i v (v ∈ H^i) and the dimension d
  and the parts of the Weil cohomology formalism that are not yet proved for the Betti cohomology (SC_MAP S4e, S4f,
  S4h) are hypotheses of the theorems, never assumed globally:
      AlgClosed   algebraic Künneth matrices are closed under sums and composition κ' P κ (S4h)
      DiagAx      the diagonal is algebraic and acts as the identity (S4e/S4h)
      LAx         the Lefschetz operator is the action of an algebraic correspondence (graph of ∪[H], S4f)
  Coordinates are compared below n only (k < n): a vector v : ℕ → R carries arbitrary values past the basis,
  which no action can reproduce, so the identities are asked on the basis indices (act_ext_lt: the action only
  reads the coordinates below n). The operators acting like an algebraic correspondence (AlgOp) contain the identity and L and are closed under
  sums and composition (algOp_id, algOp_L, algOp_add, algOp_comp), so every L^s is algebraic (algOp_Lpow).
      LefB C : ∀ i ≤ d, some algebraic correspondence inverts L^(d−i) on H^i                     (B(X))
  and the case i = d holds through the diagonal (lefB_top).
    CorrData, addM, AlgClosed, DiagAx, LAx, AlgOp, Lpow, LefB,
    act_ext, sum_ext_lt, act_ext_lt, act_add, algOp_ext, algOp_id, algOp_L, algOp_add, algOp_comp, algOp_Lpow, sub_self', lefB_top
  Lean 4 core plus lang/SCKun; proofs by hand, no axioms.
-/
import lang.SCKun

namespace SCBDef

open LibSemi LibSum SCKun

/-- the data of correspondences acting on H^*(X). -/
structure CorrData (R : Type) where
  n : Nat
  P : Nat → Nat → R
  Alg : (Nat → Nat → R) → Prop
  L : (Nat → R) → Nat → R
  Deg : Nat → (Nat → R) → Prop
  d : Nat

section
variable {R : Type} (K : CSemi R)

/-- the sum of two matrices. -/
def addM (A B : Nat → Nat → R) : Nat → Nat → R := fun i k => K.add (A i k) (B i k)

/-- algebraic Künneth matrices are closed under sums and composition (SC_MAP S4h). -/
def AlgClosed (C : CorrData R) : Prop :=
  (∀ A B, C.Alg A → C.Alg B → C.Alg (addM K A B)) ∧ (∀ A B, C.Alg A → C.Alg B → C.Alg (mm K C.n (mm K C.n A C.P) B))

/-- the diagonal is algebraic and acts as the identity. -/
def DiagAx (C : CorrData R) : Prop := Exists fun κ => C.Alg κ ∧ ∀ v k, k < C.n → act K C.n C.P κ v k = v k

/-- L is the action of an algebraic correspondence. -/
def LAx (C : CorrData R) : Prop := Exists fun κ => C.Alg κ ∧ ∀ v k, k < C.n → act K C.n C.P κ v k = C.L v k

/-- f acts like an algebraic correspondence. -/
def AlgOp (C : CorrData R) (f : (Nat → R) → Nat → R) : Prop :=
  Exists fun κ => C.Alg κ ∧ ∀ v k, k < C.n → act K C.n C.P κ v k = f v k

/-- L^s. -/
def Lpow (C : CorrData R) : Nat → (Nat → R) → Nat → R
  | 0 => fun v => v
  | s + 1 => fun v => C.L (Lpow C s v)

/-- **the standard conjecture B(X)**: for i ≤ d some algebraic correspondence inverts L^(d−i) on H^i. -/
def LefB (C : CorrData R) : Prop :=
  ∀ i, i ≤ C.d → Exists fun κ => C.Alg κ ∧ ∀ v, C.Deg i v → ∀ k, k < C.n → act K C.n C.P κ (Lpow C (C.d - i) v) k = v k

theorem act_ext (n : Nat) (P κ : Nat → Nat → R) (v w : Nat → R) (h : ∀ k, v k = w k) (k : Nat) :
    act K n P κ v k = act K n P κ w k := by
  show vm K n (vm K n v P) κ k = vm K n (vm K n w P) κ k
  have e : ∀ l, vm K n v P l = vm K n w P l := fun l =>
    sum_ext K _ _ (fun j => by show K.mul (v j) (P j l) = K.mul (w j) (P j l); rw [h j]) (rng n)
  exact sum_ext K _ _ (fun l => by show K.mul (vm K n v P l) (κ l k) = K.mul (vm K n w P l) (κ l k); rw [e l]) (rng n)

theorem sum_ext_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → sum K f (rng n) = sum K g (rng n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum_rng_succ, sum_rng_succ, sum_ext_lt f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- **the action only reads the coordinates below n.** -/
theorem act_ext_lt (n : Nat) (P κ : Nat → Nat → R) (v w : Nat → R) (h : ∀ j, j < n → v j = w j) (k : Nat) :
    act K n P κ v k = act K n P κ w k := by
  show vm K n (vm K n v P) κ k = vm K n (vm K n w P) κ k
  have e : ∀ l, vm K n v P l = vm K n w P l := fun l =>
    sum_ext_lt K (fun j => K.mul (v j) (P j l)) (fun j => K.mul (w j) (P j l)) n
      (fun j hj => by show K.mul (v j) (P j l) = K.mul (w j) (P j l); rw [h j hj])
  exact sum_ext K _ _ (fun l => by show K.mul (vm K n v P l) (κ l k) = K.mul (vm K n w P l) (κ l k); rw [e l]) (rng n)

theorem act_add (n : Nat) (P A B : Nat → Nat → R) (v : Nat → R) (k : Nat) :
    act K n P (addM K A B) v k = K.add (act K n P A v k) (act K n P B v k) := by
  show sum K (fun l => K.mul (vm K n v P l) (K.add (A l k) (B l k))) (rng n)
    = K.add (sum K (fun l => K.mul (vm K n v P l) (A l k)) (rng n)) (sum K (fun l => K.mul (vm K n v P l) (B l k)) (rng n))
  rw [← sum_add]
  exact sum_ext K _ _ (fun l => K.distrib _ _ _) (rng n)

theorem algOp_ext (C : CorrData R) (f g : (Nat → R) → Nat → R) (h : ∀ v k, k < C.n → f v k = g v k)
    (hf : AlgOp K C f) : AlgOp K C g := by
  obtain ⟨κ, hκ, e⟩ := hf
  exact ⟨κ, hκ, fun v k hk => (e v k hk).trans (h v k hk)⟩

theorem algOp_id (C : CorrData R) (hD : DiagAx K C) : AlgOp K C (fun v => v) := hD

theorem algOp_L (C : CorrData R) (hL : LAx K C) : AlgOp K C C.L := hL

theorem algOp_add (C : CorrData R) (hC : AlgClosed K C) (f g : (Nat → R) → Nat → R) (hf : AlgOp K C f) (hg : AlgOp K C g) :
    AlgOp K C (fun v k => K.add (f v k) (g v k)) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨addM K A B, hC.1 A B hA hB, fun v k hk => ?_⟩
  rw [act_add, eA v k hk, eB v k hk]

/-- **composition**: if f and g act like algebraic correspondences, so does g ∘ f (the action of B only reads
  the coordinates below n, act_ext_lt). -/
theorem algOp_comp (C : CorrData R) (hC : AlgClosed K C) (f g : (Nat → R) → Nat → R) (hf : AlgOp K C f) (hg : AlgOp K C g) :
    AlgOp K C (fun v => g (f v)) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨mm K C.n (mm K C.n A C.P) B, hC.2 A B hA hB, fun v k hk => ?_⟩
  rw [act_comp]
  exact (act_ext_lt K C.n C.P B _ _ (eA v) k).trans (eB (f v) k hk)

/-- **every power of L is algebraic.** -/
theorem algOp_Lpow (C : CorrData R) (hC : AlgClosed K C) (hD : DiagAx K C) (hL : LAx K C) :
    ∀ s, AlgOp K C (Lpow C s)
  | 0 => algOp_id K C hD
  | s + 1 => algOp_comp K C hC (Lpow C s) C.L (algOp_Lpow C hC hD hL s) (algOp_L K C hL)

theorem sub_self' : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (Nat.succ_sub_succ n n).trans (sub_self' n)

/-- **B in the middle degree i = d**: L^0 = id is inverted by the diagonal. -/
theorem lefB_top (C : CorrData R) (hD : DiagAx K C) :
    Exists fun κ => C.Alg κ ∧ ∀ v, C.Deg C.d v → ∀ k, k < C.n → act K C.n C.P κ (Lpow C (C.d - C.d) v) k = v k := by
  obtain ⟨κ, hκ, e⟩ := hD
  refine ⟨κ, hκ, fun v _ k hk => ?_⟩
  rw [sub_self' C.d]
  exact e v k hk

end

end SCBDef

#print axioms SCBDef.CorrData
#print axioms SCBDef.addM
#print axioms SCBDef.AlgClosed
#print axioms SCBDef.DiagAx
#print axioms SCBDef.LAx
#print axioms SCBDef.AlgOp
#print axioms SCBDef.Lpow
#print axioms SCBDef.LefB
#print axioms SCBDef.act_ext
#print axioms SCBDef.sum_ext_lt
#print axioms SCBDef.act_ext_lt
#print axioms SCBDef.act_add
#print axioms SCBDef.algOp_ext
#print axioms SCBDef.algOp_id
#print axioms SCBDef.algOp_L
#print axioms SCBDef.algOp_add
#print axioms SCBDef.algOp_comp
#print axioms SCBDef.algOp_Lpow
#print axioms SCBDef.sub_self'
#print axioms SCBDef.lefB_top
