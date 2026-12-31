/-
  T105. found/AFA — non-well-founded sets: graphs, bisimulation, Aczel's
  anti-foundation axiom, final coalgebras, streams.  No quotient: hypersets
  are pointed graphs with bisimilarity as the setoid relation.

  * Hypersets: pointed graphs; x ≈ y : there is a bisimulation relating the
    roots; membership z ∈ x : z ≈ (x re-rooted at a child of its root).
  * ≈ is an equivalence; membership respects ≈.
  * Coinduction: every "set bisimulation" R (members of x matched by
    R-related members of y, and back) is contained in ≈.
  * Strong extensionality: x ≈ y ⟺ x and y have the same members.
  * AFA: every graph has a decoration n ↦ (graph rooted at n), and any two
    decorations agree up to ≈ (final coalgebra of the powerset functor).
  * Foundation fails: Ω = {Ω} exists (a one-node loop), Ω ∈ Ω.
  * Streams: functions ℕ → A with the unfold map form the final coalgebra
    of A × (−): unfold commutes and is unique up to pointwise equality.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: bisimilarity ∃ S (quantification over relations = impredicative Prop).
-/

namespace Found

namespace AFA

structure HS where
  N : Type
  E : N → N → Prop
  root : N

def at' (x : HS) (n : x.N) : HS := ⟨x.N, x.E, n⟩

def Bisim (x y : HS) (S : x.N → y.N → Prop) : Prop :=
  ∀ a b, S a b → (∀ a', x.E a a' → ∃ b', y.E b b' ∧ S a' b') ∧ (∀ b', y.E b b' → ∃ a', x.E a a' ∧ S a' b')

def Eqv (x y : HS) : Prop := ∃ S, Bisim x y S ∧ S x.root y.root

def Mem (z x : HS) : Prop := ∃ c, x.E x.root c ∧ Eqv z (at' x c)

/-! ## ≈ is an equivalence -/

theorem eqv_refl (x : HS) : Eqv x x :=
  ⟨fun a b => a = b, fun a b e => by
    cases e
    exact ⟨fun a' h => ⟨a', h, rfl⟩, fun b' h => ⟨b', h, rfl⟩⟩, rfl⟩

theorem eqv_symm {x y : HS} (h : Eqv x y) : Eqv y x :=
  match h with
  | ⟨S, hS, r⟩ => ⟨fun b a => S a b, fun b a s =>
      ⟨fun b' e => match (hS a b s).2 b' e with | ⟨a', e', s'⟩ => ⟨a', e', s'⟩,
       fun a' e => match (hS a b s).1 a' e with | ⟨b', e', s'⟩ => ⟨b', e', s'⟩⟩, r⟩

theorem eqv_trans {x y z : HS} (h : Eqv x y) (k : Eqv y z) : Eqv x z :=
  match h, k with
  | ⟨S, hS, r⟩, ⟨T, hT, r'⟩ =>
    ⟨fun a c => ∃ b, S a b ∧ T b c, fun a c ⟨b, s, t⟩ =>
      ⟨fun a' e => match (hS a b s).1 a' e with
        | ⟨b', e', s'⟩ => match (hT b c t).1 b' e' with
          | ⟨c', e'', t'⟩ => ⟨c', e'', b', s', t'⟩,
       fun c' e => match (hT b c t).2 c' e with
        | ⟨b', e', t'⟩ => match (hS a b s).2 b' e' with
          | ⟨a', e'', s'⟩ => ⟨a', e'', b', s', t'⟩⟩,
     ⟨y.root, r, r'⟩⟩

/-- a bisimulation relates re-rooted graphs at related nodes -/
theorem eqv_at {x y : HS} {S : x.N → y.N → Prop} (hS : Bisim x y S) {a : x.N} {b : y.N} (s : S a b) :
    Eqv (at' x a) (at' y b) := ⟨S, hS, s⟩

/-- membership respects ≈ on the right -/
theorem mem_eqv {z x y : HS} (m : Mem z x) (h : Eqv x y) : Mem z y :=
  match m, h with
  | ⟨c, e, hz⟩, ⟨_, hS, r⟩ =>
    match (hS x.root y.root r).1 c e with
    | ⟨d, e', s⟩ => ⟨d, e', eqv_trans hz (eqv_at hS s)⟩

/-- membership respects ≈ on the left -/
theorem eqv_mem {z z' x : HS} (h : Eqv z z') (m : Mem z x) : Mem z' x :=
  match m with
  | ⟨c, e, hz⟩ => ⟨c, e, eqv_trans (eqv_symm h) hz⟩

theorem child_mem (x : HS) {c : x.N} (e : x.E x.root c) : Mem (at' x c) x := ⟨c, e, eqv_refl _⟩

/-! ## Coinduction -/

def SetBisim (R : HS → HS → Prop) : Prop :=
  ∀ x y, R x y → (∀ z, Mem z x → ∃ w, Mem w y ∧ R z w) ∧ (∀ w, Mem w y → ∃ z, Mem z x ∧ R z w)

theorem coinduction {R : HS → HS → Prop} (hR : SetBisim R) {x y : HS} (r : R x y) : Eqv x y := by
  refine ⟨fun a b => ∃ x' y', Eqv (at' x a) x' ∧ R x' y' ∧ Eqv y' (at' y b), ?_, ⟨x, y, eqv_refl x, r, eqv_refl y⟩⟩
  intro a b ⟨x', y', h1, r', h2⟩
  constructor
  · intro a' e
    have m : Mem (at' x a') x' := mem_eqv (child_mem (at' x a) e) h1
    match (hR x' y' r').1 _ m with
    | ⟨w, mw, rw⟩ =>
      match mem_eqv mw h2 with
      | ⟨b', e', hw⟩ => exact ⟨b', e', at' x a', w, eqv_refl _, rw, hw⟩
  · intro b' e
    have m : Mem (at' y b') y' := mem_eqv (child_mem (at' y b) e) (eqv_symm h2)
    match (hR x' y' r').2 _ m with
    | ⟨z, mz, rz⟩ =>
      match mem_eqv mz (eqv_symm h1) with
      | ⟨a', e', hz⟩ => exact ⟨a', e', z, at' y b', eqv_symm hz, rz, eqv_refl _⟩

/-- strong extensionality: bisimilar ⟺ same members -/
theorem ext_iff (x y : HS) : Eqv x y ↔ ∀ z, Mem z x ↔ Mem z y :=
  ⟨fun h _ => ⟨fun m => mem_eqv m h, fun m => mem_eqv m (eqv_symm h)⟩,
   fun h => coinduction (R := fun a b => ∀ z, Mem z a ↔ Mem z b)
     (fun _ _ k => ⟨fun z m => ⟨z, (k z).mp m, fun _ => Iff.rfl⟩,
                    fun w m => ⟨w, (k w).mpr m, fun _ => Iff.rfl⟩⟩) h⟩

/-! ## AFA: unique decorations -/

structure Graph where
  N : Type
  E : N → N → Prop

def dec (G : Graph) (n : G.N) : HS := ⟨G.N, G.E, n⟩

/-- the decoration: dec n has exactly the members dec c for children c -/
theorem dec_spec (G : Graph) (n : G.N) (z : HS) : Mem z (dec G n) ↔ ∃ c, G.E n c ∧ Eqv z (dec G c) :=
  Iff.rfl

def IsDecoration (G : Graph) (d : G.N → HS) : Prop :=
  ∀ n z, Mem z (d n) ↔ ∃ c, G.E n c ∧ Eqv z (d c)

theorem dec_is_decoration (G : Graph) : IsDecoration G (dec G) := dec_spec G

/-- AFA: any decoration agrees with dec up to ≈ -/
theorem decoration_unique (G : Graph) (d : G.N → HS) (hd : IsDecoration G d) (n : G.N) :
    Eqv (d n) (dec G n) :=
  coinduction (R := fun x y => ∃ m, Eqv x (d m) ∧ Eqv y (dec G m))
    (fun _ _ ⟨m, hx, hy⟩ =>
      ⟨fun z mz => match (hd m z).mp (mem_eqv mz hx) with
         | ⟨c, e, hz⟩ => ⟨dec G c, mem_eqv (child_mem (dec G m) e) (eqv_symm hy), c, hz, eqv_refl _⟩,
       fun _ mw => match mem_eqv mw hy with
         | ⟨c, e, hw⟩ => ⟨d c, mem_eqv ((hd m (d c)).mpr ⟨c, e, eqv_refl _⟩) (eqv_symm hx), c,
             eqv_refl _, hw⟩⟩)
    ⟨n, eqv_refl _, eqv_refl _⟩

/-! ## Foundation fails: Ω = {Ω} -/

def Omega : HS := ⟨Unit, fun _ _ => True, ()⟩

theorem omega_mem_self : Mem Omega Omega := ⟨(), trivial, eqv_refl _⟩

theorem omega_singleton (z : HS) : Mem z Omega ↔ Eqv z Omega :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), trivial, h⟩⟩

theorem not_foundation : ¬ ∀ x : HS, ¬ Mem x x := fun h => h Omega omega_mem_self

/-! ## Streams: the final coalgebra of A × (−) -/

section Streams
variable {A : Type}

def Stream' (A : Type) : Type := Nat → A

def hd (s : Stream' A) : A := s 0
def tl (s : Stream' A) : Stream' A := fun n => s (n + 1)

def unfold {S : Type} (c : S → A × S) (x : S) : Stream' A
  | 0 => (c x).1
  | n + 1 => unfold c (c x).2 n

/-- unfold is a coalgebra map -/
theorem unfold_hd {S : Type} (c : S → A × S) (x : S) : hd (unfold c x) = (c x).1 := rfl
theorem unfold_tl {S : Type} (c : S → A × S) (x : S) (n : Nat) :
    tl (unfold c x) n = unfold c (c x).2 n := rfl

/-- and the unique one, up to pointwise equality (bisimilarity of streams) -/
theorem unfold_unique {S : Type} (c : S → A × S) (f : S → Stream' A)
    (hh : ∀ x, hd (f x) = (c x).1) (ht : ∀ x n, tl (f x) n = f (c x).2 n) :
    ∀ n x, f x n = unfold c x n
  | 0, x => hh x
  | n + 1, x => (ht x n).trans (unfold_unique c f hh ht n (c x).2)

end Streams

end AFA

end Found

#print axioms Found.AFA.eqv_refl
#print axioms Found.AFA.eqv_symm
#print axioms Found.AFA.eqv_trans
#print axioms Found.AFA.mem_eqv
#print axioms Found.AFA.eqv_mem
#print axioms Found.AFA.coinduction
#print axioms Found.AFA.ext_iff
#print axioms Found.AFA.dec_spec
#print axioms Found.AFA.decoration_unique
#print axioms Found.AFA.omega_mem_self
#print axioms Found.AFA.omega_singleton
#print axioms Found.AFA.not_foundation
#print axioms Found.AFA.unfold_hd
#print axioms Found.AFA.unfold_tl
#print axioms Found.AFA.unfold_unique
#print axioms Found.AFA.eqv_at
#print axioms Found.AFA.child_mem
#print axioms Found.AFA.dec_is_decoration
