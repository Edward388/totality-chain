/-
  lang/SCPrim — SC_MAP step S1 (primitive decomposition), the constructive core.
  Let A, B, C be abelian groups (A = H^(i−2), B = H^i, C = H^(2d−i+2)), f : A → B (the Lefschetz operator L) and
  g : B → C (L^(d−i+1)) additive, and suppose the composite g ∘ f (= L^(d−i+2), hard Lefschetz) has a two-sided
  inverse M. Then every b ∈ B is uniquely b = p + f(a) with g(p) = 0 (p primitive):
      a = M(g b),  p = b − f(M(g b))                                   (prim_exists, prim_unique)
  i.e. H^i = P^i ⊕ L H^(i−2) with P^i = ker L^(d−i+1); iterating gives H^i = ⊕_k L^k P^(i−2k).
    AddG                abelian group (add, neg, zero and the laws)
    Additive            g (x + y) = g x + g y
    map_zero, map_neg   consequences
  Lean 4 core only; proofs by hand, no axioms.
-/

namespace SCPrim

/-- an abelian group. -/
structure AddG (V : Type) where
  add : V → V → V
  neg : V → V
  zero : V
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

section
variable {A B C : Type} (GA : AddG A) (GB : AddG B) (GC : AddG C)

/-- g is additive. -/
abbrev Additive {X Y : Type} (GX : AddG X) (GY : AddG Y) (g : X → Y) : Prop := ∀ x y, g (GX.add x y) = GY.add (g x) (g y)

theorem add_zero {V : Type} (G : AddG V) (a : V) : G.add a G.zero = a := (G.add_comm a G.zero).trans (G.zero_add a)

/-- left cancellation. -/
theorem cancel {V : Type} (G : AddG V) (a b c : V) (h : G.add a b = G.add a c) : b = c :=
  calc b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [G.add_comm (G.neg a) a, G.add_neg]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (G.add_assoc _ _ _).symm
    _ = c := by rw [G.add_comm (G.neg a) a, G.add_neg, G.zero_add]

theorem map_zero {X Y : Type} (GX : AddG X) (GY : AddG Y) (g : X → Y) (hg : Additive GX GY g) : g GX.zero = GY.zero := by
  apply cancel GY (g GX.zero)
  rw [← hg, GX.zero_add, add_zero GY]

theorem map_neg {X Y : Type} (GX : AddG X) (GY : AddG Y) (g : X → Y) (hg : Additive GX GY g) (x : X) :
    g (GX.neg x) = GY.neg (g x) := by
  apply cancel GY (g x)
  rw [← hg, GX.add_neg, GY.add_neg, map_zero GX GY g hg]

/-- **existence**: p = b − f(M(g b)) is primitive (g p = 0). -/
theorem prim_exists (f : A → B) (g : B → C) (M : C → A) (hg : Additive GB GC g)
    (hgfM : ∀ c, g (f (M c)) = c) (b : B) : g (GB.add b (GB.neg (f (M (g b))))) = GC.zero := by
  rw [hg, map_neg GB GC g hg, hgfM, GC.add_neg]

/-- the decomposition adds back up: b = p + f(a). -/
theorem prim_sum (f : A → B) (M : C → A) (g : B → C) (b : B) :
    b = GB.add (GB.add b (GB.neg (f (M (g b))))) (f (M (g b))) := by
  rw [GB.add_assoc, GB.add_comm (GB.neg _) _, GB.add_neg, add_zero GB]

/-- **uniqueness**: if b = p + f(a) with g p = 0, then a = M(g b) and p = b − f(M(g b)). -/
theorem prim_unique (f : A → B) (g : B → C) (M : C → A) (hg : Additive GB GC g)
    (hMgf : ∀ a, M (g (f a)) = a) (b p : B) (a : A) (hp : g p = GC.zero) (hb : b = GB.add p (f a)) :
    a = M (g b) ∧ p = GB.add b (GB.neg (f (M (g b)))) := by
  have ha : a = M (g b) := by rw [hb, hg, hp, GC.zero_add, hMgf]
  refine ⟨ha, ?_⟩
  rw [← ha, hb, GB.add_assoc, GB.add_neg, add_zero GB]

end

end SCPrim

#print axioms SCPrim.Additive
#print axioms SCPrim.add_zero
#print axioms SCPrim.cancel
#print axioms SCPrim.map_zero
#print axioms SCPrim.map_neg
#print axioms SCPrim.prim_exists
#print axioms SCPrim.prim_sum
#print axioms SCPrim.prim_unique
