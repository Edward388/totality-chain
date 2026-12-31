/-
  T91, NBG over ZF, part 6. found/NbgZ6 — ZFC, and the sets of a model of
  NBG:
  * ZFC: the base B1 = pairing, union, power set, infinity, choice (every set
    of nonempty pairwise disjoint sets has a choice set); NBG(B1) is
    conservative over ZF(B1) (nbg_zfc);
  * in any structure for the language ∈, M, the sets (elements with M) form
    a structure for ∈, and the relativisation of an L0 formula holds on sets
    iff the formula holds in the structure of sets;
  * Kuratowski pairs in a structure satisfying pairing: every two sets have
    a pair, and pairs determine their components up to coextension.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ5

namespace Found

namespace NBGc

open FO FOCT

/-! ## ZFC -/

/-- choice: ∀a ((∀x∈a ∃t t∈x) → (∀x∈a ∀y∈a (x ≈ y ∨ ¬∃t (t∈x ∧ t∈y))) →
  ∃c ∀x∈a ∃u (u∈x ∧ u∈c ∧ ∀s (s∈x → s∈c → s ≈ u))) -/
def acAx : Fm := .all (.imp (.all (.imp (m 0 1) (.ex (m 0 1))))
  (.imp (.all (.all (.imp (m 1 2) (.imp (m 0 2) (.disj (EqF 1 0) (.imp (.ex (.conj (m 0 2) (m 0 1))) .bot))))))
    (.ex (.all (.imp (m 0 2) (.ex (.conj (m 0 1) (.conj (m 0 2)
      (.all (.imp (m 0 2) (.imp (m 0 3) (EqF 0 1))))))))))))

def B1 (φ : Fm) : Prop := B0 φ ∨ φ = acAx

theorem base_B1 : Base B1 := fun β hb => match hb with
  | .inl h => base_B0 β h
  | .inr e => by rw [e]; exact sentence_ok acAx rfl rfl

/-- NBG with choice is conservative over ZFC -/
theorem nbg_zfc (K : CP.Classical') {φ : Fm} (hl : L0 φ) (h : PC (NBG B1) [] (relE φ)) : PC (ZF B1) [] φ :=
  nbg_conservative K base_B1 hl h

/-! ## the structure of sets of a structure for ∈, M -/

section D

variable {D : Type} (R : Nat → List D → Prop)

abbrev St : Type := {x : D // R 1 [x]}

def valL : List (St R) → List D
  | [] => []
  | s :: l => s.1 :: valL l

def Rs (r : Nat) (l : List (St R)) : Prop := R r (valL R l)

theorem mapD_val {w : Nat → D} {v : Nat → St R} (h : ∀ n, w n = (v n).1) :
    (l : List Nat) → mapD w l = valL R (mapD v l)
  | [] => rfl
  | a :: l => by
    show w a :: mapD w l = (v a).1 :: valL R (mapD v l)
    rw [h a, mapD_val h l]

theorem ext_val {w : Nat → D} {v : Nat → St R} (h : ∀ n, w n = (v n).1) (s : St R) :
    ∀ n, ext w s.1 n = (ext v s n).1
  | 0 => rfl
  | n + 1 => h n

/-- the relativisation of an L0 formula holds on sets iff it holds in the structure of sets -/
theorem rel_back : (φ : Fm) → L0 φ → (w : Nat → D) → (v : Nat → St R) → (∀ n, w n = (v n).1) →
    (Sat R (relE φ) w ↔ Sat (Rs R) φ v)
  | .atom _ _, hl, w, v, h => match hl with
    | ⟨e0, a, b, e⟩ => by
      subst e0; subst e
      show R 0 (mapD w [a, b]) ↔ R 0 (valL R (mapD v [a, b]))
      rw [mapD_val R h [a, b]]
  | .bot, _, _, _, _ => Iff.rfl
  | .conj a b, hl, w, v, h => ⟨fun ⟨x, y⟩ => ⟨(rel_back a hl.1 w v h).1 x, (rel_back b hl.2 w v h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(rel_back a hl.1 w v h).2 x, (rel_back b hl.2 w v h).2 y⟩⟩
  | .disj a b, hl, w, v, h => ⟨fun s => s.elim (fun x => Or.inl ((rel_back a hl.1 w v h).1 x))
        (fun y => Or.inr ((rel_back b hl.2 w v h).1 y)),
      fun s => s.elim (fun x => Or.inl ((rel_back a hl.1 w v h).2 x))
        (fun y => Or.inr ((rel_back b hl.2 w v h).2 y))⟩
  | .imp a b, hl, w, v, h => ⟨fun f x => (rel_back b hl.2 w v h).1 (f ((rel_back a hl.1 w v h).2 x)),
      fun f x => (rel_back b hl.2 w v h).2 (f ((rel_back a hl.1 w v h).1 x))⟩
  | .all a, hl, w, v, h =>
    ⟨fun f s => (rel_back a hl (ext w s.1) (ext v s) (ext_val R h s)).1 (f s.1 s.2),
     fun f X hX => (rel_back a hl (ext w X) (ext v ⟨X, hX⟩) (ext_val R h ⟨X, hX⟩)).2 (f ⟨X, hX⟩)⟩
  | .ex a, hl, w, v, h =>
    ⟨fun ⟨X, hX, s⟩ => ⟨⟨X, hX⟩, (rel_back a hl (ext w X) (ext v ⟨X, hX⟩) (ext_val R h ⟨X, hX⟩)).1 s⟩,
     fun ⟨s, x⟩ => ⟨s.1, s.2, (rel_back a hl (ext w s.1) (ext v s) (ext_val R h s)).2 x⟩⟩

/-- pair membership in an arbitrary structure -/
theorem PIN_gen (v : Nat → D) (w z f : Nat) :
    Sat R (PIN w z f) v ↔ ∃ P, R 1 [P] ∧ Sat R (relE OPz) (tri P (v w) (v z)) ∧ R 0 [P, v f] :=
  have e : ∀ P, Sat R (ren (opσ 0 (w + 1) (z + 1)) (relE OPz)) (ext v P) ↔ Sat R (relE OPz) (tri P (v w) (v z)) :=
    fun _ => (sat_ren R (relE OPz) _ _).trans (sat_ext R (relE OPz) (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl))
  ⟨fun ⟨P, h1, h2, h3⟩ => ⟨P, h1, (e P).1 h2, h3⟩, fun ⟨P, h1, h2, h3⟩ => ⟨P, h1, (e P).2 h2, h3⟩⟩

end D

/-! ## Kuratowski pairs -/

section E

variable {E : Type} (R : Nat → List E → Prop)

theorem ceq_trans {x y z : E} (h1 : Ceq R x y) (h2 : Ceq R y z) : Ceq R x z := fun u => (h1 u).trans (h2 u)

/-- the unfolded coextension of the formula EqF -/
def CeqC (x y : E) : Prop := ∀ s, (mem R s x → mem R s y) ∧ (mem R s y → mem R s x)

theorem c2 {x y : E} (h : CeqC R x y) : Ceq R x y := fun s => ⟨(h s).1, (h s).2⟩
theorem c1 {x y : E} (h : Ceq R x y) : CeqC R x y := fun s => ⟨(h s).1, (h s).2⟩

def Sing (u a : E) : Prop := ∀ t, mem R t u ↔ Ceq R t a
def Dbl (u a b : E) : Prop := ∀ t, mem R t u ↔ (Ceq R t a ∨ Ceq R t b)

theorem orC {A B A' B' : Prop} (f : A → A') (g : B → B') : A ∨ B → A' ∨ B' := fun h => h.elim (fun x => .inl (f x)) (fun y => .inr (g y))

/-- what the pair formula says -/
theorem op_sem (p a b : E) : OPs R p a b ↔ ∀ u, mem R u p ↔ (Sing R u a ∨ Dbl R u a b) :=
  ⟨fun h u => ⟨fun hm => orC
      (fun s t => ⟨fun x => c2 R ((s t).1 x), fun y => (s t).2 (c1 R y)⟩)
      (fun s t => ⟨fun x => orC (c2 R) (c2 R) ((s t).1 x), fun y => (s t).2 (orC (c1 R) (c1 R) y)⟩)
      ((h u).1 hm),
    fun hd => (h u).2 (orC
      (fun s t => ⟨fun x => c1 R ((s t).1 x), fun y => (s t).2 (c2 R y)⟩)
      (fun s t => ⟨fun x => orC (c1 R) (c1 R) ((s t).1 x), fun y => (s t).2 (orC (c2 R) (c2 R) y)⟩) hd)⟩,
   fun h u => ⟨fun hm => orC
      (fun s t => ⟨fun x => c1 R ((s t).1 x), fun y => (s t).2 (c2 R y)⟩)
      (fun s t => ⟨fun x => orC (c1 R) (c1 R) ((s t).1 x), fun y => (s t).2 (orC (c2 R) (c2 R) y)⟩)
      ((h u).1 hm),
    fun hd => (h u).2 (orC
      (fun s t => ⟨fun x => c2 R ((s t).1 x), fun y => (s t).2 (c1 R y)⟩)
      (fun s t => ⟨fun x => orC (c2 R) (c2 R) ((s t).1 x), fun y => (s t).2 (orC (c1 R) (c1 R) y)⟩) hd)⟩⟩

/-- pairing in a structure (the unfolded pairing axiom) -/
def Pairing : Prop := ∀ a b : E, ∃ c, ∀ u, mem R u c ↔ (Ceq R u a ∨ Ceq R u b)

theorem pairing_of {v : Nat → E} (h : Sat R pairAx v) : Pairing R := fun a b =>
  match h a b with
  | ⟨c, hc⟩ => ⟨c, fun u => ⟨fun x => orC (c2 R) (c2 R) ((hc u).1 x), fun y => (hc u).2 (orC (c1 R) (c1 R) y)⟩⟩

theorem sing_ex (hP : Pairing R) (a : E) : ∃ s, Sing R s a :=
  match hP a a with
  | ⟨s, hs⟩ => ⟨s, fun t => ⟨fun x => ((hs t).1 x).elim id id, fun y => (hs t).2 (.inl y)⟩⟩

theorem dbl_ex (hP : Pairing R) (a b : E) : ∃ d, Dbl R d a b :=
  match hP a b with
  | ⟨d, hd⟩ => ⟨d, hd⟩

/-- every two elements have a Kuratowski pair -/
theorem op_ex (hP : Pairing R) (a b : E) : ∃ p, OPs R p a b :=
  match sing_ex R hP a, dbl_ex R hP a b with
  | ⟨s, hs⟩, ⟨d, hd⟩ => match hP s d with
    | ⟨p, hp⟩ => ⟨p, (op_sem R p a b).2 (fun u =>
      ⟨fun hm => orC (fun c t => (c t).trans (hs t)) (fun c t => (c t).trans (hd t)) ((hp u).1 hm),
       fun h => (hp u).2 (orC (fun x t => (x t).trans (hs t).symm) (fun x t => (x t).trans (hd t).symm) h)⟩)⟩

theorem sing_self {s a : E} (h : Sing R s a) : mem R a s := (h a).2 (ceq_refl R a)

/-- pairs determine their components -/
theorem op_inj (hP : Pairing R) {p a b a' b' : E} (h1 : OPs R p a b) (h2 : OPs R p a' b') :
    Ceq R a a' ∧ Ceq R b b' :=
  have o1 := (op_sem R p a b).1 h1
  have o2 := (op_sem R p a' b').1 h2
  match sing_ex R hP a, dbl_ex R hP a b, dbl_ex R hP a' b' with
  | ⟨s, hs⟩, ⟨d, hd⟩, ⟨d', hd'⟩ =>
    have ha : Ceq R a a' := ((o2 s).1 ((o1 s).2 (.inl hs))).elim
      (fun h => (h a).1 (sing_self R hs))
      (fun h => ceq_symm R ((hs a').1 ((h a').2 (.inl (ceq_refl R a')))))
    have bd : mem R b d := (hd b).2 (.inr (ceq_refl R b))
    have bd' : mem R b' d' := (hd' b').2 (.inr (ceq_refl R b'))
    have dd := (o2 d).1 ((o1 d).2 (.inr hd))
    have dd' := (o1 d').1 ((o2 d').2 (.inr hd'))
    -- b' is coextensive with a or with b
    have b'ab : Ceq R b' a ∨ Ceq R b' b := dd'.elim (fun h => .inl ((h b').1 bd')) (fun h => (h b').1 bd')
    have hb : Ceq R b b' := dd.elim
      (fun h =>
        -- b ≈ a' ≈ a
        have bA : Ceq R b a := ceq_trans R ((h b).1 bd) (ceq_symm R ha)
        b'ab.elim (fun x => ceq_trans R bA (ceq_symm R x)) (fun x => ceq_symm R x))
      (fun h => ((h b).1 bd).elim
        (fun bA' =>
          -- b ≈ a' ≈ a
          have bA : Ceq R b a := ceq_trans R bA' (ceq_symm R ha)
          b'ab.elim (fun x => ceq_trans R bA (ceq_symm R x)) (fun x => ceq_symm R x))
        id)
    ⟨ha, hb⟩

end E

end NBGc

end Found

#print axioms Found.NBGc.base_B1
#print axioms Found.NBGc.nbg_zfc
#print axioms Found.NBGc.mapD_val
#print axioms Found.NBGc.rel_back
#print axioms Found.NBGc.PIN_gen
#print axioms Found.NBGc.op_sem
#print axioms Found.NBGc.pairing_of
#print axioms Found.NBGc.op_ex
#print axioms Found.NBGc.op_inj
#print axioms Found.NBGc.ext_val
#print axioms Found.NBGc.ceq_trans
#print axioms Found.NBGc.c2
#print axioms Found.NBGc.c1
#print axioms Found.NBGc.orC
#print axioms Found.NBGc.sing_ex
#print axioms Found.NBGc.dbl_ex
#print axioms Found.NBGc.sing_self
