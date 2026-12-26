/-
  lib/acc/AccVecSp.lean — T46 shared library, P vs NP cell 5' (round 583, Yu ladder Y4a). Vectors over a commutative
  ring as functions Nat -> R compared on the first N coordinates; linear combinations lcF L a = sum_i a_i L_i of a list;
  the span InSp N L as an inductive closure (zero, generators, sums, scalar multiples, equality on [0, N)); every
  span element is a linear combination (inSp_lcF) and conversely (lcF_inSp); span is transitive (inSp_trans).
    lcF, lcF_add, lcF_smul, lcF_zero, InSp, lcF_inSp, gen_lcF, inSp_lcF, inSp_trans, inSp_mono
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac
namespace LibAccVecSp
set_option autoImplicit false
open DetChain

variable {R : Type} (K : CRing R)

/-- The linear combination sum_i a_i L_i. -/
def lcF : List (Nat → R) → (Nat → R) → Nat → R
  | [], _ => fun _ => K.zero
  | v :: L, a => fun j => K.add (K.mul (a 0) (v j)) (lcF L (fun i => a (i + 1)) j)

theorem lcF_add : ∀ (L : List (Nat → R)) (a b : Nat → R) j,
    lcF K L (fun i => K.add (a i) (b i)) j = K.add (lcF K L a j) (lcF K L b j)
  | [], _, _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | v :: L, a, b, j => by
    show K.add (K.mul (K.add (a 0) (b 0)) (v j)) (lcF K L (fun i => K.add (a (i + 1)) (b (i + 1))) j)
      = K.add (K.add (K.mul (a 0) (v j)) (lcF K L (fun i => a (i + 1)) j)) (K.add (K.mul (b 0) (v j)) (lcF K L (fun i => b (i + 1)) j))
    rw [lcF_add L (fun i => a (i + 1)) (fun i => b (i + 1)) j]; lib_ring

theorem lcF_smul (c : R) : ∀ (L : List (Nat → R)) (a : Nat → R) j,
    lcF K L (fun i => K.mul c (a i)) j = K.mul c (lcF K L a j)
  | [], _, _ => by show K.zero = K.mul c K.zero; lib_ring
  | v :: L, a, j => by
    show K.add (K.mul (K.mul c (a 0)) (v j)) (lcF K L (fun i => K.mul c (a (i + 1))) j)
      = K.mul c (K.add (K.mul (a 0) (v j)) (lcF K L (fun i => a (i + 1)) j))
    rw [lcF_smul c L (fun i => a (i + 1)) j]; lib_ring

theorem lcF_zero : ∀ (L : List (Nat → R)) j, lcF K L (fun _ => K.zero) j = K.zero
  | [], _ => rfl
  | v :: L, j => by
    show K.add (K.mul K.zero (v j)) (lcF K L (fun _ => K.zero) j) = K.zero
    rw [lcF_zero L j]; lib_ring

/-- The span of L, compared on the first N coordinates. -/
inductive InSp (N : Nat) (L : List (Nat → R)) : (Nat → R) → Prop
  | zero : InSp N L (fun _ => K.zero)
  | gen (v : Nat → R) : v ∈ L → InSp N L v
  | add (v w : Nat → R) : InSp N L v → InSp N L w → InSp N L (fun j => K.add (v j) (w j))
  | smul (c : R) (v : Nat → R) : InSp N L v → InSp N L (fun j => K.mul c (v j))
  | congr (v w : Nat → R) : InSp N L v → (∀ j, j < N → v j = w j) → InSp N L w

theorem lcF_inSp (N : Nat) : ∀ (L : List (Nat → R)) (a : Nat → R), InSp K N L (lcF K L a)
  | [], _ => InSp.zero
  | v :: L, a => by
    have h1 : InSp K N (v :: L) (fun j => K.mul (a 0) (v j)) := InSp.smul _ _ (InSp.gen v (List.Mem.head L))
    have h2 : ∀ M : List (Nat → R), (∀ w, w ∈ L → w ∈ M) → ∀ u, InSp K N L u → InSp K N M u := by
      intro M hM u hu
      induction hu with
      | zero => exact InSp.zero
      | gen w hw => exact InSp.gen w (hM w hw)
      | add _ _ _ _ i1 i2 => exact InSp.add _ _ i1 i2
      | smul c _ _ i1 => exact InSp.smul c _ i1
      | congr _ _ _ he i1 => exact InSp.congr _ _ i1 he
    have h3 := h2 (v :: L) (fun w hw => List.Mem.tail v hw) _ (lcF_inSp N L (fun i => a (i + 1)))
    exact InSp.add _ _ h1 h3

theorem inSp_mono (N : Nat) (L M : List (Nat → R)) (hM : ∀ w, w ∈ L → w ∈ M) :
    ∀ u, InSp K N L u → InSp K N M u := by
  intro u hu
  induction hu with
  | zero => exact InSp.zero
  | gen w hw => exact InSp.gen w (hM w hw)
  | add _ _ _ _ i1 i2 => exact InSp.add _ _ i1 i2
  | smul c _ _ i1 => exact InSp.smul c _ i1
  | congr _ _ _ he i1 => exact InSp.congr _ _ i1 he

/-- A generator is a linear combination (a one-hot coefficient vector). -/
theorem gen_lcF : ∀ (L : List (Nat → R)) (v : Nat → R), v ∈ L → ∃ a : Nat → R, ∀ j, v j = lcF K L a j
  | [], _, h => nomatch h
  | w :: L, v, h => by
    cases h with
    | head =>
      refine ⟨fun i => cond (Nat.beq i 0) K.one K.zero, fun j => ?_⟩
      show w j = K.add (K.mul K.one (w j)) (lcF K L (fun i => cond (Nat.beq (i + 1) 0) K.one K.zero) j)
      have e : lcF K L (fun i => cond (Nat.beq (i + 1) 0) K.one K.zero) j = K.zero := lcF_zero K L j
      rw [e]; lib_ring
    | tail _ hm =>
      obtain ⟨a, ha⟩ := gen_lcF L v hm
      refine ⟨fun i => Nat.casesOn (motive := fun _ => R) i K.zero a, fun j => ?_⟩
      show v j = K.add (K.mul K.zero (w j)) (lcF K L a j)
      rw [← ha j]; lib_ring

/-- **Every span element is a linear combination.** -/
theorem inSp_lcF (N : Nat) (L : List (Nat → R)) : ∀ u, InSp K N L u → ∃ a : Nat → R, ∀ j, j < N → u j = lcF K L a j := by
  intro u hu
  induction hu with
  | zero => exact ⟨fun _ => K.zero, fun j _ => (lcF_zero K L j).symm⟩
  | gen v hv =>
    obtain ⟨a, ha⟩ := gen_lcF K L v hv
    exact ⟨a, fun j _ => ha j⟩
  | add v w _ _ i1 i2 =>
    obtain ⟨a, ha⟩ := i1
    obtain ⟨b, hb⟩ := i2
    refine ⟨fun i => K.add (a i) (b i), fun j hj => ?_⟩
    show K.add (v j) (w j) = _
    rw [lcF_add, ha j hj, hb j hj]
  | smul c v _ i1 =>
    obtain ⟨a, ha⟩ := i1
    refine ⟨fun i => K.mul c (a i), fun j hj => ?_⟩
    show K.mul c (v j) = _
    rw [lcF_smul, ha j hj]
  | congr v w _ he i1 =>
    obtain ⟨a, ha⟩ := i1
    exact ⟨a, fun j hj => (he j hj).symm.trans (ha j hj)⟩

/-- **Span is transitive.** -/
theorem inSp_trans (N : Nat) (L M : List (Nat → R)) (hM : ∀ m, m ∈ M → InSp K N L m) :
    ∀ u, InSp K N M u → InSp K N L u := by
  intro u hu
  induction hu with
  | zero => exact InSp.zero
  | gen w hw => exact hM w hw
  | add _ _ _ _ i1 i2 => exact InSp.add _ _ i1 i2
  | smul c _ _ i1 => exact InSp.smul c _ i1
  | congr _ _ _ he i1 => exact InSp.congr _ _ i1 he

end LibAccVecSp

#print axioms LibAccVecSp.lcF
#print axioms LibAccVecSp.lcF_add
#print axioms LibAccVecSp.lcF_smul
#print axioms LibAccVecSp.lcF_zero
#print axioms LibAccVecSp.InSp
#print axioms LibAccVecSp.lcF_inSp
#print axioms LibAccVecSp.inSp_mono
#print axioms LibAccVecSp.gen_lcF
#print axioms LibAccVecSp.inSp_lcF
#print axioms LibAccVecSp.inSp_trans
