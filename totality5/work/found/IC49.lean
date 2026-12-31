/-
  T153 ((infinity,1)-categories), part 49. found/IC49 — full
  subcategories: for a predicate P on the vertices of X (respecting
  equality), the simplicial set of simplices all of whose vertices satisfy
  P.  Every horn of the full subcategory that fills in X fills in the full
  subcategory (each vertex of the filler lies on a face of the horn, since
  a horn of dimension >= 2 has at least two faces besides the missing one);
  so full subcategories of quasi-categories (Kan complexes) are
  quasi-categories (Kan complexes).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC48

namespace Found

namespace IC

open Simp

universe w

/-- the vertex i of an n-simplex -/
def ptD (n i : Nat) (hi : i ≤ n) : DHom 0 n := ⟨fun _ => i, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => hi⟩

section full

variable (X : SSet.{w}) (P : (V X).car → Prop) (hP : ∀ {x x' : (V X).car}, (V X).eqv x x' → P x → P x')

include hP in
theorem vtx_map {m n : Nat} (g : DHom m n) (σ : (X.obj (n : Nat)).car)
    (hσ : ∀ i (hi : i ≤ n), P (mp X (ptD n i hi) σ)) : ∀ i (hi : i ≤ m), P (mp X (ptD m i hi) (mp X g σ)) :=
  fun i hi => hP ((V X).symm ((V X).trans (mp_comp X _ _ _) (mp_resp X (g := ptD n (g.f i) (g.bound i hi))
    (fun _ _ => rfl) σ))) (hσ (g.f i) (g.bound i hi))

/-- the full subcategory on the vertices satisfying P -/
def FullSub : SSet.{w} where
  obj := fun (n : Nat) => ⟨{ σ : (X.obj (n : Nat)).car // ∀ i (hi : i ≤ n), P (mp X (ptD n i hi) σ) },
    fun a b => (X.obj (n : Nat)).eqv a.1 b.1, fun a => (X.obj (n : Nat)).refl a.1,
    fun h => (X.obj (n : Nat)).symm h, fun h k => (X.obj (n : Nat)).trans h k⟩
  map g σ := ⟨mp X g σ.1, vtx_map X P hP g σ.1 σ.2⟩
  map_eqv {_ _} g {_ _} h := X.map_eqv g h
  map_resp σ e := X.map_resp σ.1 e
  map_id n σ := X.map_id n σ.1
  map_comp f g σ := X.map_comp f g σ.1

/-- the inclusion of the full subcategory -/
def fullIncl : PNat (FullSub X P hP) X where
  app _ σ := σ.1
  app_eqv _ {_ _} h := h
  nat _ _ := (X.obj _).refl _

/-- a third index -/
theorem pick3 : ∀ (i k N : Nat), 2 ≤ N → ∃ j, j ≤ N ∧ j ≠ i ∧ j ≠ k
  | _ + 1, _ + 1, _, _ => ⟨0, Nat.zero_le _, fun e => Nat.noConfusion e, fun e => Nat.noConfusion e⟩
  | 0, 0, _, hN => ⟨1, Nat.le_trans (Nat.le_succ 1) hN, fun e => Nat.noConfusion e, fun e => Nat.noConfusion e⟩
  | 0, 1, _, hN => ⟨2, hN, fun e => Nat.noConfusion e, fun e => Nat.noConfusion (Nat.succ.inj e)⟩
  | 0, _ + 2, _, hN => ⟨1, Nat.le_trans (Nat.le_succ 1) hN, fun e => Nat.noConfusion e,
      fun e => Nat.noConfusion (Nat.succ.inj e)⟩
  | 1, 0, _, hN => ⟨2, hN, fun e => Nat.noConfusion (Nat.succ.inj e), fun e => Nat.noConfusion e⟩
  | _ + 2, 0, _, hN => ⟨1, Nat.le_trans (Nat.le_succ 1) hN, fun e => Nat.noConfusion (Nat.succ.inj e),
      fun e => Nat.noConfusion e⟩

/-- a horn of the full subcategory, as a horn of X -/
def hornIn {n k : Nat} (h : Horn (FullSub X P hP) n k) : Horn X n k :=
  ⟨fun i => (h.x i).1, fun i j a b c d => h.compat i j a b c d⟩

theorem dg_le_of {j i N : Nat} (hj : j ≤ N + 1) (hi : i ≤ N + 1) (hij : i ≠ j) : dg (Nat.pred j) i ≤ N :=
  match Nat.lt_or_ge (dg (Nat.pred j) i) (N + 1) with
  | .inl hl => Nat.le_of_lt_succ hl
  | .inr hg => absurd (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (sk_ge (Nat.le_trans hj hg)).symm)
      (Nat.le_trans (Nat.le_of_eq (sk_dg hij)) hi)) hg) (Nat.not_succ_le_self _)

/-- a filler in X of a horn of the full subcategory lies in the full subcategory -/
theorem full_fill {n k : Nat} (h : Horn (FullSub X P hP) n k) (σ : (X.obj (n + 2 : Nat)).car)
    (hf : Fills (hornIn X P hP h) σ) : ∃ τ, Fills h τ :=
  ⟨⟨σ, fun i hi => match pick3 i k (n + 2) (Nat.le_add_left 2 n) with
    | ⟨j, hj, hji, hjk⟩ =>
      have hij : i ≠ j := fun e => hji e.symm
      have hi' : dg (Nat.pred j) i ≤ n + 1 := dg_le_of hj hi hij
      have hv := (h.x j).2 (dg (Nat.pred j) i) hi'
      hP ((V X).trans (mp_eqv X _ ((X.obj (n + 1 : Nat)).symm (hf j hj hjk)))
        ((V X).trans (mp_comp X _ _ _) (mp_resp X (g := ptD (n + 2) i hi) (fun _ _ => sk_dg hij) σ))) hv⟩,
    fun i hi hik => hf i hi hik⟩

theorem quasi_full (hQ : Quasi X) : Quasi (FullSub X P hP) :=
  fun n k h0 hk h => match hQ n k h0 hk (hornIn X P hP h) with
    | ⟨σ, hf⟩ => full_fill X P hP h σ hf

theorem kan_full (hK : Kan X) : Kan (FullSub X P hP) :=
  fun n k hk h => match hK n k hk (hornIn X P hP h) with
    | ⟨σ, hf⟩ => full_fill X P hP h σ hf

end full

end IC

end Found

#print axioms Found.IC.vtx_map
#print axioms Found.IC.FullSub
#print axioms Found.IC.pick3
#print axioms Found.IC.full_fill
#print axioms Found.IC.quasi_full
#print axioms Found.IC.kan_full
#print axioms Found.IC.dg_le_of
