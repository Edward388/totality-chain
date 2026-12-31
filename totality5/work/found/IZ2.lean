/-
  Shared tool R3, part 2. found/IZ2 — ordinals inside a model of ZF:
  * transitive sets and ordinals (transitive sets of transitive sets; with
    foundation these are the von Neumann ordinals), both definable and
    invariant under coextension;
  * members of ordinals are ordinals;
  * trichotomy: any two ordinals are comparable (x ∈ y, x ≈ y or y ∈ x),
    by a double ∈-minimal counterexample (foundation, classical point);
  * every nonempty definable collection of ordinals has an ∈-least member.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ1

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

def Trans (x : M.D) : Prop := ∀ y z, In M y x → In M z y → In M z x

def Ord (x : M.D) : Prop := Trans M x ∧ ∀ y, In M y x → Trans M y

theorem def_Trans (i : Nat) : Def M (fun v => Trans M (v i)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_mem M 1 (i + 2))
    (def_imp M (def_mem M 0 1) (def_mem M 0 (i + 2))))))

theorem def_Ord (i : Nat) : Def M (fun v => Ord M (v i)) :=
  def_and M (def_Trans M i) (def_congr M (fun _ => Iff.rfl)
    (def_all M (def_imp M (def_mem M 0 (i + 1)) (def_Trans M 0))))

theorem mem_ceq_l {x x' y : M.D} (e : Ceq M.R x x') (h : In M x y) : In M x' y :=
  mem_resp M.R (extD M) e (ceq_refl M.R y) h

theorem mem_ceq_r {x y y' : M.D} (e : Ceq M.R y y') (h : In M x y) : In M x y' := (e x).1 h

theorem trans_resp {x x' : M.D} (e : Ceq M.R x x') (h : Trans M x) : Trans M x' := fun y z hy hz =>
  mem_ceq_r M e (h y z (mem_ceq_r M (ceq_symm M.R e) hy) hz)

theorem ord_resp {x x' : M.D} (e : Ceq M.R x x') (h : Ord M x) : Ord M x' :=
  ⟨trans_resp M e h.1, fun y hy => h.2 y (mem_ceq_r M (ceq_symm M.R e) hy)⟩

theorem ord_mem {x y : M.D} (hx : Ord M x) (hy : In M y x) : Ord M y :=
  ⟨hx.2 y hy, fun z hz => hx.2 z (hx.1 y z hy hz)⟩

/-- comparability -/
def Cmp (x y : M.D) : Prop := In M x y ∨ Ceq M.R x y ∨ In M y x

theorem def_Cmp (i j : Nat) : Def M (fun v => Cmp M (v i) (v j)) :=
  def_or M (def_mem M i j) (def_or M (def_ceq M i j) (def_mem M j i))

/-- no set is a member of itself -/
theorem not_mem_self (x : M.D) : ¬ In M x x := fun hxx =>
  match found M (P := fun v => In M (v 0) (v 0)) (def_mem M 0 0) (fun _ => x) ⟨x, hxx⟩ with
  | ⟨y, hy, hmin⟩ => hmin y hy hy

/-- trichotomy for ordinals -/
theorem ord_cmp (K : CP.Classical') {x y : M.D} (hx : Ord M x) (hy : Ord M y) : Cmp M x y := by
  -- predicate: x is an ordinal with an incomparable ordinal partner
  let Bad : (Nat → M.D) → Prop := fun v => Ord M (v 0) ∧ ∃ d, Ord M d ∧ ¬ Cmp M (v 0) d
  have hBad : Def M Bad := def_and M (def_Ord M 0)
    (def_ex M (def_and M (def_Ord M 0) (def_not M (def_Cmp M 1 0))))
  refine CP.dne K _ (fun hn => ?_)
  have ex : ∃ a, Bad (ext (fun _ => x) a) := ⟨x, hx, y, hy, hn⟩
  match found M hBad (fun _ => x) ex with
  | ⟨a, ⟨ha, b0, hb0, hab0⟩, amin⟩ =>
    -- minimal partner b for a
    let Bad2 : (Nat → M.D) → Prop := fun v => Ord M (v 0) ∧ ¬ Cmp M (v 1) (v 0)
    have hBad2 : Def M Bad2 := def_and M (def_Ord M 0) (def_not M (def_Cmp M 1 0))
    match found M hBad2 (fun _ => a) ⟨b0, hb0, hab0⟩ with
    | ⟨b, ⟨hb, hab⟩, bmin⟩ =>
      -- every member of a is comparable with b and lies in b
      have h1 : ∀ z, In M z a → In M z b := fun z hz => by
        have hzo : Ord M z := ord_mem M ha hz
        have czb : Cmp M z b := CP.dne K _ (fun hnc => amin z hz ⟨hzo, b, hb, hnc⟩)
        match czb with
        | .inl h => exact h
        | .inr (.inl e) => exact (hab (.inr (.inr (mem_ceq_l M e hz)))).elim
        | .inr (.inr h) => exact (hab (.inr (.inr (ha.1 z b hz h)))).elim
      have h2 : ∀ z, In M z b → In M z a := fun z hz => by
        have hzo : Ord M z := ord_mem M hb hz
        have caz : Cmp M a z := CP.dne K _ (fun hnc => bmin z hz ⟨hzo, hnc⟩)
        match caz with
        | .inl h => exact (hab (.inl (hb.1 z a hz h))).elim
        | .inr (.inl e) => exact (hab (.inl (mem_ceq_l M (ceq_symm M.R e) hz))).elim
        | .inr (.inr h) => exact h
      exact hab (.inr (.inl (fun z => ⟨h1 z, h2 z⟩)))

/-- least elements of definable collections of ordinals -/
theorem ord_least (K : CP.Classical') {P : (Nat → M.D) → Prop} (hP : Def M P) (v : Nat → M.D)
    (hex : ∃ a, Ord M a ∧ P (ext v a)) :
    ∃ a, Ord M a ∧ P (ext v a) ∧ ∀ b, Ord M b → P (ext v b) → In M a b ∨ Ceq M.R a b :=
  match found M (def_and M (def_Ord M 0) hP) v hex with
  | ⟨a, ⟨ha, hpa⟩, amin⟩ => ⟨a, ha, hpa, fun b hb hpb =>
    match ord_cmp M K ha hb with
    | .inl h => .inl h
    | .inr (.inl e) => .inr e
    | .inr (.inr h) => (amin b h ⟨hb, hpb⟩).elim⟩

end IZ

end Found

#print axioms Found.IZ.def_Ord
#print axioms Found.IZ.ord_resp
#print axioms Found.IZ.ord_mem
#print axioms Found.IZ.not_mem_self
#print axioms Found.IZ.ord_cmp
#print axioms Found.IZ.ord_least
#print axioms Found.IZ.def_Trans
#print axioms Found.IZ.mem_ceq_l
#print axioms Found.IZ.mem_ceq_r
#print axioms Found.IZ.trans_resp
#print axioms Found.IZ.def_Cmp
