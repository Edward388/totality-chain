/-
  T185 (Fagin: NP = ESO), part 4. found/Fg4 — satisfaction of first-order
  formulas is invariant under isomorphisms of finite structures (a
  bijection of universes respecting all relations on tuples from the
  universe).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg3

namespace Found

namespace Fg

open Gt

/-- an isomorphism respecting all relations -/
structure FIsoA (A B : FStr) where
  f : Nat → Nat
  g : Nat → Nat
  f_lt : ∀ x, x < A.n → f x < B.n
  g_lt : ∀ y, y < B.n → g y < A.n
  gf : ∀ x, x < A.n → g (f x) = x
  fg : ∀ y, y < B.n → f (g y) = y
  rel_pres : ∀ i args, AllLtG A.n args → B.rel i (lmapG f args) = A.rel i args

theorem lmap_comp_eq {X Y Z : Type} (f : X → Y) (g : Y → Z) (h : X → Z) (e : ∀ x, g (f x) = h x) :
    (l : List X) → lmapG g (lmapG f l) = lmapG h l
  | [] => rfl
  | x :: l => by
    show g (f x) :: lmapG g (lmapG f l) = h x :: lmapG h l
    rw [e x, lmap_comp_eq f g h e l]

theorem allLt_lmap {n : Nat} (v : Nat → Nat) (hv : ∀ k, v k < n) : (l : List Nat) → AllLtG n (lmapG v l)
  | [] => trivial
  | k :: l => ⟨hv k, allLt_lmap v hv l⟩

/-- satisfaction depends only on the values of the valuation -/
theorem sat_congr (A : FStr) : (φ : FFm) → ∀ {v w : Nat → Nat}, (∀ k, v k = w k) → (Sat A v φ ↔ Sat A w φ)
  | .rel i args, v, w, h => by
    show A.rel i (lmapG v args) = true ↔ A.rel i (lmapG w args) = true
    rw [lmapG_congr args (fun k _ => h k)]
  | .eq a b, v, w, h => by
    show v a = v b ↔ w a = w b
    rw [h a, h b]
  | .neg φ, _, _, h => ⟨fun x y => x ((sat_congr A φ h).2 y), fun x y => x ((sat_congr A φ h).1 y)⟩
  | .conj φ ψ, _, _, h => ⟨fun ⟨x, y⟩ => ⟨(sat_congr A φ h).1 x, (sat_congr A ψ h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(sat_congr A φ h).2 x, (sat_congr A ψ h).2 y⟩⟩
  | .disj φ ψ, _, _, h => ⟨fun x => x.elim (fun y => .inl ((sat_congr A φ h).1 y)) (fun y => .inr ((sat_congr A ψ h).1 y)),
      fun x => x.elim (fun y => .inl ((sat_congr A φ h).2 y)) (fun y => .inr ((sat_congr A ψ h).2 y))⟩
  | .ex φ, v, w, h =>
    have hc : ∀ x k, consV v x k = consV w x k := fun x k => match k with
      | 0 => rfl
      | k + 1 => h k
    ⟨fun ⟨x, hx, y⟩ => ⟨x, hx, (sat_congr A φ (hc x)).1 y⟩, fun ⟨x, hx, y⟩ => ⟨x, hx, (sat_congr A φ (hc x)).2 y⟩⟩
  | .all φ, v, w, h =>
    have hc : ∀ x k, consV v x k = consV w x k := fun x k => match k with
      | 0 => rfl
      | k + 1 => h k
    ⟨fun y x hx => (sat_congr A φ (hc x)).1 (y x hx), fun y x hx => (sat_congr A φ (hc x)).2 (y x hx)⟩

/-- isomorphisms preserve satisfaction (valuations into the universe) -/
theorem sat_iso {A B : FStr} (φi : FIsoA A B) : (φ : FFm) → ∀ (v : Nat → Nat), (∀ k, v k < A.n) →
    (Sat A v φ ↔ Sat B (fun k => φi.f (v k)) φ)
  | .rel i args, v, hv => by
    show A.rel i (lmapG v args) = true ↔ B.rel i (lmapG (fun k => φi.f (v k)) args) = true
    rw [← lmap_comp_eq v φi.f _ (fun _ => rfl) args, φi.rel_pres i _ (allLt_lmap v hv args)]
  | .eq a b, v, hv => ⟨fun h => by show φi.f (v a) = φi.f (v b); rw [h],
      fun h => by
        have e : φi.f (v a) = φi.f (v b) := h
        have h' : φi.g (φi.f (v a)) = φi.g (φi.f (v b)) := by rw [e]
        rw [φi.gf _ (hv a), φi.gf _ (hv b)] at h'
        exact h'⟩
  | .neg φ, v, hv => ⟨fun h h' => h ((sat_iso φi φ v hv).2 h'), fun h h' => h ((sat_iso φi φ v hv).1 h')⟩
  | .conj φ ψ, v, hv => ⟨fun ⟨h1, h2⟩ => ⟨(sat_iso φi φ v hv).1 h1, (sat_iso φi ψ v hv).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(sat_iso φi φ v hv).2 h1, (sat_iso φi ψ v hv).2 h2⟩⟩
  | .disj φ ψ, v, hv => ⟨fun h => h.elim (fun y => .inl ((sat_iso φi φ v hv).1 y)) (fun y => .inr ((sat_iso φi ψ v hv).1 y)),
      fun h => h.elim (fun y => .inl ((sat_iso φi φ v hv).2 y)) (fun y => .inr ((sat_iso φi ψ v hv).2 y))⟩
  | .all φ, v, hv => ⟨fun h y hy => (sat_congr B φ (v := fun k => φi.f (consV v (φi.g y) k))
        (w := consV (fun k => φi.f (v k)) y) (fun k => match k with
          | 0 => φi.fg y hy
          | _ + 1 => rfl)).1 ((sat_iso φi φ (consV v (φi.g y)) (fun k => match k with
            | 0 => φi.g_lt y hy
            | k + 1 => hv k)).1 (h (φi.g y) (φi.g_lt y hy))),
      fun h x hx => (sat_iso φi φ (consV v x) (fun k => match k with
          | 0 => hx
          | k + 1 => hv k)).2 ((sat_congr B φ (v := consV (fun k => φi.f (v k)) (φi.f x))
            (w := fun k => φi.f (consV v x k)) (fun k => match k with
              | 0 => rfl
              | _ + 1 => rfl)).1 (h (φi.f x) (φi.f_lt x hx)))⟩
  | .ex φ, v, hv => ⟨fun ⟨x, hx, h⟩ => ⟨φi.f x, φi.f_lt x hx,
        (sat_congr B φ (v := fun k => φi.f (consV v x k)) (w := consV (fun k => φi.f (v k)) (φi.f x))
          (fun k => match k with
          | 0 => rfl
          | _ + 1 => rfl)).1 ((sat_iso φi φ (consV v x) (fun k => match k with
            | 0 => hx
            | k + 1 => hv k)).1 h)⟩,
      fun ⟨y, hy, h⟩ => ⟨φi.g y, φi.g_lt y hy, (sat_iso φi φ (consV v (φi.g y)) (fun k => match k with
          | 0 => φi.g_lt y hy
          | k + 1 => hv k)).2 ((sat_congr B φ (v := consV (fun k => φi.f (v k)) y)
            (w := fun k => φi.f (consV v (φi.g y) k)) (fun k => match k with
            | 0 => (φi.fg y hy).symm
            | _ + 1 => rfl)).1 h)⟩⟩

end Fg

end Found

#print axioms Found.Fg.sat_congr
#print axioms Found.Fg.sat_iso
#print axioms Found.Fg.lmap_comp_eq
#print axioms Found.Fg.allLt_lmap
