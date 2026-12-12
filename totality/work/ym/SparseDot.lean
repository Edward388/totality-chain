/-
  ym/SparseDot — T27, cycle 56 (general R×T certificates, step 1): sparse plaquettes against predicate cochains.
  A plaquette given by the list S of its link indices is the dense vector indV k L S (entry i = multiplicity of k + i in S);
  a cochain given by a predicate p on link indices is fvV k L p. Then
      dot (indV k L S) (fvV k L p) = #{s ∈ S : memR k L s ∧ p s}       (dot_sparse)
  and memR 0 L s holds for every s < L (memR_of). So the parity conditions of min_area become counting statements about
  the four links of a plaquette.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaExp
import ym.Box3Area

namespace SparseDot

open AnimalDeg

def cntN (k : Nat) : List Nat → Nat
  | [] => 0
  | s :: S => (if s = k then 1 else 0) + cntN k S

def indV (k : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | L + 1, S => cntN k S :: indV (k + 1) L S

def fvV (k : Nat) : Nat → (Nat → Bool) → List Nat
  | 0, _ => []
  | L + 1, p => (if p k = true then 1 else 0) :: fvV (k + 1) L p

def memR (k : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | L + 1, s => (s == k) || memR (k + 1) L s

def cntP (q : Nat → Bool) : List Nat → Nat
  | [] => 0
  | s :: S => (if q s = true then 1 else 0) + cntP q S

theorem cntP_false : ∀ S : List Nat, cntP (fun _ => false) S = 0
  | [] => rfl
  | _ :: S => by show 0 + cntP (fun _ => false) S = 0; rw [cntP_false S]

theorem cntP_add (q r : Nat → Bool) (hd : ∀ s, (q s && r s) = false) : ∀ S : List Nat,
    cntP (fun s => q s || r s) S = cntP q S + cntP r S
  | [] => rfl
  | s :: S => by
    show (if (q s || r s) = true then 1 else 0) + cntP (fun s => q s || r s) S = ((if q s = true then 1 else 0) + cntP q S) + ((if r s = true then 1 else 0) + cntP r S)
    rw [cntP_add q r hd S]
    have h := hd s
    generalize cntP q S = a; generalize cntP r S = b
    cases hq : q s <;> cases hr : r s <;> rw [hq, hr] at h
    · show 0 + (a + b) = (0 + a) + (0 + b); lib_nat
    · show 1 + (a + b) = (0 + a) + (1 + b); lib_nat
    · show 1 + (a + b) = (1 + a) + (0 + b); lib_nat
    · exact absurd h (fun e => Bool.noConfusion e)

theorem beq_self : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_of_eq (s k : Nat) (h : s = k) : (s == k) = true := by subst h; exact beq_self s

theorem cnt_single (k : Nat) (b : Bool) : ∀ S : List Nat,
    cntN k S * (if b = true then 1 else 0) = cntP (fun s => (s == k) && b) S
  | [] => Nat.zero_mul _
  | s :: S => by
    show ((if s = k then 1 else 0) + cntN k S) * (if b = true then 1 else 0) =
      (if ((s == k) && b) = true then 1 else 0) + cntP (fun s => (s == k) && b) S
    rw [← cnt_single k b S]
    generalize cntN k S = a
    by_cases h : s = k
    · rw [FiniteRecChain.ite_pos' _ _ h, beq_of_eq s k h]
      cases b
      · show (1 + a) * 0 = 0 + a * 0; lib_nat
      · show (1 + a) * 1 = 1 + a * 1; lib_nat
    · rw [FiniteRecChain.ite_neg' _ _ h,
        show (s == k) = false from Bool.of_not_eq_true (fun e => h (Box3Area.beq_nat s k e))]
      generalize (if b = true then 1 else 0) = c
      show (0 + a) * c = 0 + a * c; lib_nat

/-- **dot of a sparse plaquette with a predicate cochain = the number of its links in range satisfying p.** -/
theorem dot_sparse (p : Nat → Bool) (S : List Nat) : ∀ (L k : Nat),
    dot (indV k L S) (fvV k L p) = cntP (fun s => memR k L s && p s) S
  | 0, k => (cntP_false S).symm
  | L + 1, k => by
    show cntN k S * (if p k = true then 1 else 0) + dot (indV (k + 1) L S) (fvV (k + 1) L p) =
      cntP (fun s => ((s == k) || memR (k + 1) L s) && p s) S
    rw [cnt_single, dot_sparse p S L (k + 1)]
    have e1 : ∀ s, (((s == k) || memR (k + 1) L s) && p s) = (((s == k) && p k) || (memR (k + 1) L s && p s)) := by
      intro s
      cases hs : (s == k)
      · rfl
      · rw [Box3Area.beq_nat s k hs]
        cases p k <;> cases memR (k + 1) L k <;> rfl
    rw [cntP_ext _ _ e1]
    refine (cntP_add _ _ ?_ S).symm
    intro s
    cases hs : (s == k)
    · rfl
    · rw [Box3Area.beq_nat s k hs]
      cases p k
      · rfl
      · show (true && (memR (k + 1) L k && true)) = false
        rw [memR_lt (k + 1) L k (Nat.le_refl _)]; rfl
where
  cntP_ext (q r : Nat → Bool) (h : ∀ s, q s = r s) : ∀ S : List Nat, cntP q S = cntP r S
    | [] => rfl
    | s :: S => by
      show (if q s = true then 1 else 0) + cntP q S = (if r s = true then 1 else 0) + cntP r S
      rw [h s, cntP_ext q r h S]
  memR_lt : ∀ (k L s : Nat), s + 1 ≤ k → memR k L s = false
    | _, 0, _, _ => rfl
    | k, L + 1, s, h => by
      show ((s == k) || memR (k + 1) L s) = false
      rw [show (s == k) = false from Bool.of_not_eq_true (fun e => Nat.lt_irrefl k (by rw [Box3Area.beq_nat s k e] at h; exact h)),
        memR_lt (k + 1) L s (Nat.le_succ_of_le h)]
      rfl

/-- memR 0 L s for s < L (more generally k ≤ s < k + L). -/
theorem memR_of : ∀ (L k s : Nat), k ≤ s → s + 1 ≤ k + L → memR k L s = true
  | 0, k, s, h1, h2 => absurd (Nat.le_trans h2 (Nat.le_refl _)) (fun h => Nat.lt_irrefl s (Nat.le_trans h h1))
  | L + 1, k, s, h1, h2 => by
    show ((s == k) || memR (k + 1) L s) = true
    rcases Nat.lt_or_eq_of_le h1 with hl | he
    · rw [memR_of L (k + 1) s hl (by rw [show k + 1 + L = k + (L + 1) by lib_nat]; exact h2)]
      cases (s == k) <;> rfl
    · rw [beq_of_eq s k he.symm]; rfl

end SparseDot

#print axioms SparseDot.cntN
#print axioms SparseDot.indV
#print axioms SparseDot.fvV
#print axioms SparseDot.memR
#print axioms SparseDot.cntP
#print axioms SparseDot.cntP_false
#print axioms SparseDot.cntP_add
#print axioms SparseDot.beq_self
#print axioms SparseDot.beq_of_eq
#print axioms SparseDot.cnt_single
#print axioms SparseDot.dot_sparse
#print axioms SparseDot.memR_of
