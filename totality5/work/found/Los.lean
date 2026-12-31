/-
  T190 line. found/Los — Łoś's theorem for all first-order formulas, in the
  classical point (found/ClassicalPoint): for an ultrafilter U on I and
  structures (M i, R i), a formula holds in the ultraproduct (Tarski
  semantics on the product, atoms decided by U) iff the set of indices where
  it holds belongs to U.  Choice gives the witnesses for ∀/∃ (each M i is
  inhabited).  Syntax: the first-order formulas of found/FOCompleteness.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.FOCompleteness
import found.ClassicalPoint

namespace Found

namespace Los

open CP FO

structure Ultra (I : Type) where
  mem : (I → Prop) → Prop
  univ : mem (fun _ => True)
  up : ∀ {A B : I → Prop}, (∀ i, A i → B i) → mem A → mem B
  inter : ∀ {A B : I → Prop}, mem A → mem B → mem (fun i => A i ∧ B i)
  proper : ¬ mem (fun _ => False)
  ultra : ∀ A, mem A ∨ mem (fun i => ¬ A i)

variable {I : Type} (U : Ultra I) (M : I → Type) (R : (i : I) → Nat → List (M i) → Prop)

/-- satisfaction in one factor -/
def sat (i : I) : Fm → (Nat → M i) → Prop
  | .atom r l, v => R i r (mapD v l)
  | .bot, _ => False
  | .conj a b, v => sat i a v ∧ sat i b v
  | .disj a b, v => sat i a v ∨ sat i b v
  | .imp a b, v => sat i a v → sat i b v
  | .all a, v => ∀ m, sat i a (ext v m)
  | .ex a, v => ∃ m, sat i a (ext v m)

/-- Tarski satisfaction in the ultraproduct (elements: all sections) -/
def psat : Fm → (Nat → (i : I) → M i) → Prop
  | .atom r l, w => U.mem (fun i => R i r (mapD (fun n => w n i) l))
  | .bot, _ => False
  | .conj a b, w => psat a w ∧ psat b w
  | .disj a b, w => psat a w ∨ psat b w
  | .imp a b, w => psat a w → psat b w
  | .all a, w => ∀ x : (i : I) → M i, psat a (ext w x)
  | .ex a, w => ∃ x : (i : I) → M i, psat a (ext w x)

theorem sat_ext (i : I) : (φ : Fm) → {v v' : Nat → M i} → (∀ n, v n = v' n) → (sat M R i φ v ↔ sat M R i φ v')
  | .atom r l, _, _, h => by show R i r _ ↔ R i r _; rw [mapD_ext h l]
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, _, _, h => ⟨fun ⟨x, y⟩ => ⟨(sat_ext i a h).mp x, (sat_ext i b h).mp y⟩,
      fun ⟨x, y⟩ => ⟨(sat_ext i a h).mpr x, (sat_ext i b h).mpr y⟩⟩
  | .disj a b, _, _, h => ⟨fun x => x.elim (fun x => Or.inl ((sat_ext i a h).mp x)) (fun y => Or.inr ((sat_ext i b h).mp y)),
      fun x => x.elim (fun x => Or.inl ((sat_ext i a h).mpr x)) (fun y => Or.inr ((sat_ext i b h).mpr y))⟩
  | .imp a b, _, _, h => ⟨fun f x => (sat_ext i b h).mp (f ((sat_ext i a h).mpr x)),
      fun f x => (sat_ext i b h).mpr (f ((sat_ext i a h).mp x))⟩
  | .all a, _, _, h => ⟨fun f m => (sat_ext i a (ext_ext h m)).mp (f m), fun f m => (sat_ext i a (ext_ext h m)).mpr (f m)⟩
  | .ex a, _, _, h => ⟨fun ⟨m, x⟩ => ⟨m, (sat_ext i a (ext_ext h m)).mp x⟩, fun ⟨m, x⟩ => ⟨m, (sat_ext i a (ext_ext h m)).mpr x⟩⟩

theorem ext_at (w : Nat → (i : I) → M i) (x : (i : I) → M i) (i : I) :
    ∀ n, (fun n => ext w x n i) n = ext (fun n => w n i) (x i) n
  | 0 => rfl
  | _ + 1 => rfl

variable (K : Classical') (hne : (i : I) → M i)

include K hne in
/-- Łoś's theorem -/
theorem los : (φ : Fm) → (w : Nat → (i : I) → M i) →
    (psat U M R φ w ↔ U.mem (fun i => sat M R i φ (fun n => w n i)))
  | .atom _ _, _ => Iff.rfl
  | .bot, _ => ⟨fun h => h.elim, fun h => U.proper h⟩
  | .conj a b, w => ⟨fun ⟨x, y⟩ => U.inter ((los a w).mp x) ((los b w).mp y),
      fun h => ⟨(los a w).mpr (U.up (fun _ h => h.1) h), (los b w).mpr (U.up (fun _ h => h.2) h)⟩⟩
  | .disj a b, w => ⟨fun h => h.elim (fun x => U.up (fun _ h => Or.inl h) ((los a w).mp x))
        (fun y => U.up (fun _ h => Or.inr h) ((los b w).mp y)),
      fun h => (U.ultra (fun i => sat M R i a (fun n => w n i))).elim (fun ha => Or.inl ((los a w).mpr ha))
        (fun hna => Or.inr ((los b w).mpr (U.up (fun _ hh => hh.2.elim (fun x => (hh.1 x).elim) id) (U.inter hna h))))⟩
  | .imp a b, w => ⟨fun f => (U.ultra (fun i => sat M R i a (fun n => w n i))).elim
        (fun ha => U.up (fun _ hb _ => hb) ((los b w).mp (f ((los a w).mpr ha))))
        (fun hna => U.up (fun _ na x => (na x).elim) hna),
      fun h x => (los b w).mpr (U.up (fun _ hh => hh.1 hh.2) (U.inter h ((los a w).mp x)))⟩
  | .all a, w => ⟨fun f => (U.ultra (fun i => ∀ m, sat M R i a (ext (fun n => w n i) m))).elim id (fun hnq => by
        let P : (i : I) → M i → Prop := fun i m => ¬ sat M R i a (ext (fun n => w n i) m) ∨
          ∀ m', sat M R i a (ext (fun n => w n i) m')
        have hP : ∀ i, ∃ m, P i m := fun i =>
          (K.lem (∀ m', sat M R i a (ext (fun n => w n i) m'))).elim (fun hall => ⟨hne i, Or.inr hall⟩)
            (fun hn => dne K _ (fun hno => hn (fun m' => dne K _ (fun hs => hno ⟨m', Or.inl hs⟩))))
        let x : (i : I) → M i := fun i => K.ch (P i) (hP i)
        have hx : ∀ i, P i (x i) := fun i => K.ch_spec (P i) (hP i)
        have h1 := (los a (ext w x)).mp (f x)
        have h2 : U.mem (fun i => sat M R i a (ext (fun n => w n i) (x i))) :=
          U.up (fun i h => (sat_ext M R i a (ext_at M w x i)).mp h) h1
        exact (U.proper (U.up (fun i hh => (hx i).elim (fun hn => hn hh.2) (fun ha => hh.1 ha)) (U.inter hnq h2))).elim),
      fun h x => (los a (ext w x)).mpr (U.up (fun i hq => (sat_ext M R i a (ext_at M w x i)).mpr (hq (x i))) h)⟩
  | .ex a, w => ⟨fun ⟨x, hx⟩ => U.up (fun i h => ⟨x i, (sat_ext M R i a (ext_at M w x i)).mp h⟩) ((los a (ext w x)).mp hx),
      fun h => by
        let P : (i : I) → M i → Prop := fun i m => sat M R i a (ext (fun n => w n i) m) ∨
          ¬ ∃ m', sat M R i a (ext (fun n => w n i) m')
        have hP : ∀ i, ∃ m, P i m := fun i =>
          (K.lem (∃ m', sat M R i a (ext (fun n => w n i) m'))).elim (fun ⟨m', hm⟩ => ⟨m', Or.inl hm⟩)
            (fun hn => ⟨hne i, Or.inr hn⟩)
        let x : (i : I) → M i := fun i => K.ch (P i) (hP i)
        have hx : ∀ i, P i (x i) := fun i => K.ch_spec (P i) (hP i)
        refine ⟨x, (los a (ext w x)).mpr (U.up (fun i he => (sat_ext M R i a (ext_at M w x i)).mpr
          ((hx i).elim id (fun hn => (hn he).elim))) h)⟩⟩

end Los

end Found

#print axioms Found.Los.los
#print axioms Found.Los.sat_ext
#print axioms Found.Los.ext_at
