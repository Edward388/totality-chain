/-
  lib/CompLaws.lean — T46 shared library: composition of polynomials (lib/PolyComp.compP) is a ring map in
  the outer argument and associative, coefficientwise (CEq), over any commutative ring:
    compP_ceq    CEq p p' ⇒ CEq (p ∘ q) (p' ∘ q)
    compP_add    (p + s) ∘ q ≡ p ∘ q + s ∘ q
    compP_mulC   (c p) ∘ q ≡ c (p ∘ q)
    compP_mul    (p s) ∘ q ≡ (p ∘ q)(s ∘ q)
    compP_assoc  (f ∘ r) ∘ q ≡ f ∘ (r ∘ q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyComp
import lib.CfRing
import lib.ResCoprime

namespace LibCompLaws
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp

variable {R : Type} (K : CRing R)

theorem cf_single0 (j : Nat) : cf K [K.zero] j = K.zero := by cases j with | zero => rfl | succ j => rfl

theorem cf_mulP_zero_r (p q : List R) (hq : ∀ j, cf K q j = K.zero) (T : Nat) : cf K (mulP K p q) T = K.zero := by
  rw [cf_mulP_congr K p p q [] (fun _ => rfl) hq, LibResMulFirstAll.cf_mulP_comm]; rfl

theorem cf_compP_cons (q : List R) (c : R) (p : List R) (j : Nat) :
    cf K (compP K q (c :: p)) j = K.add (cf K [c] j) (cf K (mulP K q (compP K q p)) j) := by
  show cf K (addP K [c] (mulP K q (compP K q p))) j = _
  rw [cf_addP]

theorem compP_zero (q : List R) : ∀ p : List R, CEq K p [] → CEq K (compP K q p) []
  | [], _ => fun _ => rfl
  | a :: p, h => fun j => by
    rw [cf_compP_cons, cf_mulP_zero_r K q _ (compP_zero q p (fun i => h (i + 1)))]
    show K.add (cf K [a] j) K.zero = K.zero
    have ha : a = K.zero := h 0
    rw [ha, cf_single0]; lib_ring

theorem compP_ceq (q : List R) : ∀ p p' : List R, CEq K p p' → CEq K (compP K q p) (compP K q p')
  | [], p', h => fun j => (compP_zero K q p' (fun i => (h i).symm) j).symm
  | a :: p, [], h => compP_zero K q (a :: p) h
  | a :: p, b :: p', h => fun j => by
    have hab : a = b := h 0
    rw [cf_compP_cons, cf_compP_cons, hab,
      cf_mulP_congr K q q _ _ (fun _ => rfl) (compP_ceq q p p' (fun i => h (i + 1)))]

theorem compP_add (q : List R) : ∀ p s : List R, CEq K (compP K q (addP K p s)) (addP K (compP K q p) (compP K q s))
  | [], s => fun j => by show cf K (compP K q s) j = cf K (addP K [] (compP K q s)) j; rfl
  | a :: p, [] => fun j => by
    show cf K (compP K q (a :: p)) j = cf K (addP K (compP K q (a :: p)) []) j
    rw [cf_addP]; show _ = K.add _ K.zero; lib_ring
  | a :: p, b :: s => fun j => by
    show cf K (compP K q (K.add a b :: addP K p s)) j = _
    rw [cf_compP_cons, cf_addP, cf_compP_cons, cf_compP_cons,
      cf_mulP_congr K q q _ _ (fun _ => rfl) (compP_add q p s), cf_mulP_addP_r]
    have h1 : cf K [K.add a b] j = K.add (cf K [a] j) (cf K [b] j) := by
      cases j with
      | zero => rfl
      | succ j => show K.zero = K.add K.zero K.zero; lib_ring
    rw [h1]; lib_ring

theorem compP_mulC (q : List R) (c : R) : ∀ p : List R, CEq K (compP K q (mulC K c p)) (mulC K c (compP K q p))
  | [] => fun _ => by show K.zero = cf K (mulC K c []) _; rfl
  | a :: p => fun j => by
    show cf K (compP K q (K.mul c a :: mulC K c p)) j = _
    rw [cf_compP_cons, cf_mulC, cf_compP_cons, cf_mulP_congr K q q _ _ (fun _ => rfl) (compP_mulC q c p),
      LibResMulFirstAll.cf_mulP_comm, cf_mulP_mulC, LibResMulFirstAll.cf_mulP_comm K q]
    have h1 : cf K [K.mul c a] j = K.mul c (cf K [a] j) := by
      cases j with
      | zero => rfl
      | succ j => show K.zero = K.mul c K.zero; lib_ring
    rw [h1]; lib_ring

theorem cf_mulP_single (a : R) (S : List R) (j : Nat) : cf K (mulP K [a] S) j = K.mul a (cf K S j) := by
  show cf K (addP K (mulC K a S) (K.zero :: mulP K [] S)) j = _
  rw [cf_addP, cf_mulC]
  show K.add _ (cf K [K.zero] j) = _
  rw [cf_single0]; lib_ring

/-- **(p s) ∘ q ≡ (p ∘ q)(s ∘ q).** -/
theorem compP_mul (q s : List R) : ∀ p : List R, CEq K (compP K q (mulP K p s)) (mulP K (compP K q p) (compP K q s))
  | [] => fun _ => rfl
  | a :: p => fun j => by
    show cf K (compP K q (addP K (mulC K a s) (K.zero :: mulP K p s))) j = _
    rw [compP_add, cf_addP, compP_mulC, cf_mulC, cf_compP_cons,
      cf_mulP_congr K q q _ _ (fun _ => rfl) (compP_mul q s p), cf_single0]
    show _ = cf K (mulP K (addP K [a] (mulP K q (compP K q p))) (compP K q s)) j
    rw [cf_mulP_addP_l, cf_mulP_single, cf_mulP_assoc]; lib_ring

/-- **(f ∘ r) ∘ q ≡ f ∘ (r ∘ q).** -/
theorem compP_assoc (q r : List R) : ∀ f : List R, CEq K (compP K q (compP K r f)) (compP K (compP K q r) f)
  | [] => fun _ => rfl
  | c :: f => fun j => by
    show cf K (compP K q (addP K [c] (mulP K r (compP K r f)))) j = _
    rw [compP_add, cf_addP, compP_mul, cf_compP_cons K (compP K q r),
      cf_mulP_congr K _ _ _ _ (fun _ => rfl) (compP_assoc q r f)]
    have h1 : cf K (compP K q [c]) j = cf K [c] j := by
      rw [cf_compP_cons, cf_mulP_zero_r K q _ (fun _ => rfl)]; lib_ring
    rw [h1]

end LibCompLaws

#print axioms LibCompLaws.cf_single0
#print axioms LibCompLaws.cf_mulP_zero_r
#print axioms LibCompLaws.cf_compP_cons
#print axioms LibCompLaws.compP_zero
#print axioms LibCompLaws.compP_ceq
#print axioms LibCompLaws.compP_add
#print axioms LibCompLaws.compP_mulC
#print axioms LibCompLaws.cf_mulP_single
#print axioms LibCompLaws.compP_mul
#print axioms LibCompLaws.compP_assoc
