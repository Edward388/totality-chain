/-
  T209 slice L3b. found/ETCSZF2 — products agree between the set point
  (Aczel's V) and the topos point (setoids):
  * Kuratowski pairs ⟨x,y⟩ = {{x},{x,y}} are injective up to ≈
    (opair_inj), and respect ≈ (opair_resp);
  * the set product a × b = {⟨x,y⟩ | x ∈ a, y ∈ b} satisfies
    El (a × b) ≅ El a × El b (the topos product) as setoids.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ETCSZF

namespace Found

namespace ETCSZF2

open WF Core ETCSZF

def single (x : V.{0}) : V.{0} := IZF.pair x x
def opair (x y : V.{0}) : V.{0} := IZF.pair (single x) (IZF.pair x y)

theorem in_pair_l (a b : V.{0}) : Mem a (IZF.pair a b) := (IZF.pair_spec a b a).mpr (Or.inl (eq_refl _))
theorem in_pair_r (a b : V.{0}) : Mem b (IZF.pair a b) := (IZF.pair_spec a b b).mpr (Or.inr (eq_refl _))

/-- if a ≈ pair c d then a's members are ≈ c or ≈ d -/
theorem of_eq_pair {z a c d : V.{0}} (e : Eq' a (IZF.pair c d)) (m : Mem z a) : Eq' z c ∨ Eq' z d :=
  (IZF.pair_spec c d z).mp (mem_resp_right m e)

theorem single_eq {x c d : V.{0}} (e : Eq' (single x) (IZF.pair c d)) : Eq' x c ∨ Eq' x d :=
  of_eq_pair e (in_pair_l x x)

theorem eq_single {x y : V.{0}} (e : Eq' (single x) (single y)) : Eq' x y :=
  (single_eq e).elim id id

theorem pair_resp {a a' b b' : V.{0}} (ha : Eq' a a') (hb : Eq' b b') : Eq' (IZF.pair a b) (IZF.pair a' b') :=
  extensionality _ _ (fun z =>
    ⟨fun m => (IZF.pair_spec a' b' z).mpr (((IZF.pair_spec a b z).mp m).elim
        (fun h => Or.inl (eq_trans _ _ _ h ha)) (fun h => Or.inr (eq_trans _ _ _ h hb))),
     fun m => (IZF.pair_spec a b z).mpr (((IZF.pair_spec a' b' z).mp m).elim
        (fun h => Or.inl (eq_trans _ _ _ h (eq_symm _ _ ha))) (fun h => Or.inr (eq_trans _ _ _ h (eq_symm _ _ hb))))⟩)

theorem opair_resp {x x' y y' : V.{0}} (hx : Eq' x x') (hy : Eq' y y') : Eq' (opair x y) (opair x' y') :=
  pair_resp (pair_resp hx hx) (pair_resp hx hy)

theorem opair_inj {x y x' y' : V.{0}} (e : Eq' (opair x y) (opair x' y')) : Eq' x x' ∧ Eq' y y' := by
  -- first components
  have hx : Eq' x x' := by
    rcases of_eq_pair e (in_pair_l (single x) (IZF.pair x y)) with h | h
    · exact eq_single h
    · exact eq_symm _ _ ((of_eq_pair (eq_symm _ _ h) (in_pair_l x' y')).elim id id)
  refine ⟨hx, ?_⟩
  rcases of_eq_pair e (in_pair_r (single x) (IZF.pair x y)) with h | h
  · -- pair x y ≈ single x'  ⇒ y ≈ x'
    have hyx : Eq' y x' := (of_eq_pair h (in_pair_r x y)).elim id id
    rcases of_eq_pair (eq_symm _ _ e) (in_pair_r (single x') (IZF.pair x' y')) with k | k
    · have : Eq' y' x := (of_eq_pair k (in_pair_r x' y')).elim id id
      exact eq_trans _ _ _ hyx (eq_trans _ _ _ (eq_symm _ _ hx) (eq_symm _ _ this))
    · have k' : Eq' (IZF.pair x' y') (single x') := eq_trans _ _ _ k h
      have : Eq' y' x' := (of_eq_pair k' (in_pair_r x' y')).elim id id
      exact eq_trans _ _ _ hyx (eq_symm _ _ this)
  · rcases of_eq_pair h (in_pair_r x y) with k | k
    · have hyx : Eq' y x' := k
      rcases of_eq_pair (eq_symm _ _ h) (in_pair_r x' y') with l | l
      · exact eq_trans _ _ _ hyx (eq_trans _ _ _ (eq_symm _ _ hx) (eq_symm _ _ l))
      · exact eq_symm _ _ l
    · exact k

/-- the set product -/
def prodV (a b : V.{0}) : V.{0} := .sup (a.I × b.I) (fun p => opair (a.f p.1) (b.f p.2))

theorem prod_iso (a b : V.{0}) : Iso' (El (prodV a b)) (prodS (El a) (El b)) :=
  ⟨⟨fun p => p, fun h => opair_inj h⟩, ⟨fun p => p, fun h => opair_resp h.1 h.2⟩,
   fun _ => eq_refl _, fun _ => ⟨eq_refl _, eq_refl _⟩⟩

/-! ## exponentials: the set of (graphs of) functions -/

def graph (a b : V.{0}) (h : a.I → b.I) : V.{0} := .sup a.I (fun i => opair (a.f i) (b.f (h i)))

def Resp' (a b : V.{0}) (h : a.I → b.I) : Prop :=
  ∀ i j, Eq' (a.f i) (a.f j) → Eq' (b.f (h i)) (b.f (h j))

/-- b^a: graphs of ≈-respecting index functions (CZF-style exponentiation) -/
def expV (a b : V.{0}) : V.{0} := .sup {h : a.I → b.I // Resp' a b h} (fun h => graph a b h.val)

theorem graph_eq_iff (a b : V.{0}) (h k : {h : a.I → b.I // Resp' a b h}) :
    Eq' (graph a b h.val) (graph a b k.val) ↔ ∀ i, Eq' (b.f (h.val i)) (b.f (k.val i)) :=
  ⟨fun e i => match e.1 i with
    | ⟨j, ej⟩ => match opair_inj ej with
      | ⟨ea, eb⟩ => eq_trans _ _ _ eb (k.property j i (eq_symm _ _ ea)),
   fun hp => ⟨fun i => ⟨i, opair_resp (eq_refl _) (hp i)⟩, fun j => ⟨j, opair_resp (eq_refl _) (hp j)⟩⟩⟩

theorem exp_iso (a b : V.{0}) : Iso' (El (expV a b)) (expS (El a) (El b)) :=
  ⟨⟨fun h => ⟨h.val, fun e => h.property _ _ e⟩, fun e => (graph_eq_iff a b _ _).mp e⟩,
   ⟨fun F => ⟨F.fn, fun _ _ e => F.resp e⟩, fun e => (graph_eq_iff a b _ _).mpr e⟩,
   fun h => (graph_eq_iff a b h h).mpr (fun _ => eq_refl _), fun _ _ => eq_refl _⟩

end ETCSZF2

end Found

#print axioms Found.ETCSZF2.opair_inj
#print axioms Found.ETCSZF2.opair_resp
#print axioms Found.ETCSZF2.prod_iso
#print axioms Found.ETCSZF2.graph_eq_iff
#print axioms Found.ETCSZF2.exp_iso
#print axioms Found.ETCSZF2.in_pair_l
#print axioms Found.ETCSZF2.in_pair_r
#print axioms Found.ETCSZF2.of_eq_pair
#print axioms Found.ETCSZF2.single_eq
#print axioms Found.ETCSZF2.eq_single
#print axioms Found.ETCSZF2.pair_resp
