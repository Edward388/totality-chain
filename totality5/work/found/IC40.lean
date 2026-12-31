/-
  T153 ((infinity,1)-categories), part 40. found/IC40 — the
  infinity-category of spaces as a simplicial set: S = N^hc(Kan), the
  homotopy coherent nerve of the simplicial category of Kan complexes (of
  universe w).  An n-simplex is
    * Kan complexes X_0, ..., X_n,
    * maps phi_ij : (Delta^1)^(i,j) x X_i -> X_j (the cubes of IC39),
    * phi_ii = id, and phi_ij = phi_tj ∘ phi_it on the face c_t = 1
      (i < t < j): a simplicial functor C[Delta^n] -> Kan.
  A map g : [m] -> [n] acts by X'_i = X_(g i), phi'_ij = phi_(g i)(g j) ∘
  (g_* x id).  Two n-simplices are identified when their Kan complexes are
  equal and their maps agree after transport along these equalities.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC39

namespace Found

namespace IC

open Simp

universe w

/-! ## transport along equalities of simplicial sets -/

def castS {A B : SSet.{w}} (e : A = B) {q : Nat} (x : (A.obj (q : Nat)).car) : (B.obj (q : Nat)).car :=
  @Eq.rec SSet.{w} A (fun B _ => (B.obj (q : Nat)).car) x B e

/-- psi agrees with phi after transport -/
def PhiRel {C A A' B B' : SSet.{w}} (eA : A = A') (eB : B = B') (φ : PNat (SProd C A) B)
    (ψ : PNat (SProd C A') B') : Prop :=
  ∀ (q : Nat) (c : (C.obj (q : Nat)).car) (x : (A.obj (q : Nat)).car),
    (B'.obj (q : Nat)).eqv (castS eB (φ.app q (c, x))) (ψ.app q (c, castS eA x))

theorem phiRel_symm {C A A' B B' : SSet.{w}} {eA : A = A'} {eB : B = B'} {φ : PNat (SProd C A) B}
    {ψ : PNat (SProd C A') B'} (h : PhiRel eA eB φ ψ) : PhiRel eA.symm eB.symm ψ φ := by
  cases eA; cases eB
  exact fun q c x => (B.obj (q : Nat)).symm (h q c x)

theorem phiRel_trans {C A A' A'' B B' B'' : SSet.{w}} {eA : A = A'} {eB : B = B'} {eA' : A' = A''}
    {eB' : B' = B''} {φ : PNat (SProd C A) B} {ψ : PNat (SProd C A') B'} {χ : PNat (SProd C A'') B''}
    (h : PhiRel eA eB φ ψ) (h' : PhiRel eA' eB' ψ χ) : PhiRel (eA.trans eA') (eB.trans eB') φ χ := by
  cases eA; cases eB; cases eA'; cases eB'
  exact fun q c x => (B.obj (q : Nat)).trans (h q c x) (h' q c x)

/-! ## simplices of S -/

/-- an n-simplex of N^hc(Kan) -/
structure SpX (n : Nat) : Type (w + 1) where
  X : Nat → SSet.{w}
  kan : ∀ i, i ≤ n → Kan (X i)
  φ : (i j : Nat) → i ≤ j → j ≤ n → PNat (SProd (CubeS.{w} i j) (X i)) (X j)
  unit : ∀ i (hi : i ≤ n) (q : Nat) (c : ((CubeS.{w} i i).obj (q : Nat)).car) (x : ((X i).obj (q : Nat)).car),
    ((X i).obj (q : Nat)).eqv ((φ i i (Nat.le_refl i) hi).app q (c, x)) x
  comp : ∀ i t j (hit : i < t) (htj : t < j) (hj : j ≤ n) (q : Nat) (c : ((CubeS.{w} i j).obj (q : Nat)).car)
    (x : ((X i).obj (q : Nat)).car), (∀ r, r ≤ q → (c.down t).f r = 1) →
    ((X j).obj (q : Nat)).eqv ((φ i j (Nat.le_of_lt (Nat.lt_trans hit htj)) hj).app q (c, x))
      ((φ t j (Nat.le_of_lt htj) hj).app q
        (c, (φ i t (Nat.le_of_lt hit) (Nat.le_trans (Nat.le_of_lt htj) hj)).app q (c, x)))

/-- identification of n-simplices -/
def SpEq {n : Nat} (σ τ : SpX.{w} n) : Prop :=
  ∃ e : (∀ i, i ≤ n → σ.X i = τ.X i), ∀ i j (hij : i ≤ j) (hj : j ≤ n),
    PhiRel (e i (Nat.le_trans hij hj)) (e j hj) (σ.φ i j hij hj) (τ.φ i j hij hj)

theorem spEq_refl {n : Nat} (σ : SpX.{w} n) : SpEq σ σ :=
  ⟨fun _ _ => rfl, fun _ j _ _ q _ _ => ((σ.X j).obj (q : Nat)).refl _⟩

theorem spEq_symm {n : Nat} {σ τ : SpX.{w} n} (h : SpEq σ τ) : SpEq τ σ :=
  match h with
  | ⟨e, he⟩ => ⟨fun i hi => (e i hi).symm, fun i j hij hj => phiRel_symm (he i j hij hj)⟩

theorem spEq_trans {n : Nat} {σ τ υ : SpX.{w} n} (h : SpEq σ τ) (h' : SpEq τ υ) : SpEq σ υ :=
  match h, h' with
  | ⟨e, he⟩, ⟨e', he'⟩ => ⟨fun i hi => (e i hi).trans (e' i hi),
      fun i j hij hj => phiRel_trans (he i j hij hj) (he' i j hij hj)⟩

/-! ## the action of the simplex category -/

section pull

variable {m n : Nat} (g : DHom m n) (σ : SpX.{w} n)

/-- phi'_ij = phi_(g i)(g j) ∘ (g_* x id) -/
def pbPhi (i j : Nat) (hij : i ≤ j) (hj : j ≤ m) : PNat (SProd (CubeS.{w} i j) (σ.X (g.f i))) (σ.X (g.f j)) where
  app q z := (σ.φ (g.f i) (g.f j) (dmono g hij hj) (g.bound j hj)).app q (⟨cm g i j z.1.down⟩, z.2)
  app_eqv q {_ _} e := (σ.φ _ _ _ _).app_eqv q ⟨fun t _ _ r hr => cm_eqv g e.1 t r hr, e.2⟩
  nat {q' _} h z := ((σ.X (g.f j)).obj (q' : Nat)).trans
    ((σ.φ _ _ _ _).app_eqv q' ⟨fun _ _ _ _ _ => rfl, ((σ.X (g.f i)).obj (q' : Nat)).refl _⟩)
    ((σ.φ _ _ (dmono g hij hj) (g.bound j hj)).nat h (⟨cm g i j z.1.down⟩, z.2))

/-- the composition law with a degenerate first step (a = u) -/
theorem compB {a u b : Nat} (e : a = u) (hab : a ≤ b) (hub : u ≤ b) (hb : b ≤ n) {q : Nat}
    (C C' D : Nat → DHom q 1) (hC : CEq u b C C') (x : ((σ.X a).obj (q : Nat)).car) :
    ((σ.X b).obj (q : Nat)).eqv ((σ.φ a b hab hb).app q (⟨C⟩, x))
      ((σ.φ u b hub hb).app q (⟨C'⟩, (σ.φ a u (Nat.le_of_eq e) (Nat.le_trans hub hb)).app q (⟨D⟩, x))) := by
  cases e
  exact (σ.φ a b hab hb).app_eqv q ⟨hC, ((σ.X a).obj (q : Nat)).symm (σ.unit a (Nat.le_trans hab hb) q ⟨D⟩ x)⟩

/-- the composition law with a degenerate second step (u = b) -/
theorem compC {a u b : Nat} (e : u = b) (hab : a ≤ b) (hau : a ≤ u) (hb : b ≤ n) {q : Nat}
    (C D E : Nat → DHom q 1) (hC : CEq a u C D) (x : ((σ.X a).obj (q : Nat)).car) :
    ((σ.X b).obj (q : Nat)).eqv ((σ.φ a b hab hb).app q (⟨C⟩, x))
      ((σ.φ u b (Nat.le_of_eq e) hb).app q (⟨E⟩, (σ.φ a u hau (Nat.le_trans (Nat.le_of_eq e) hb)).app q (⟨D⟩, x))) := by
  cases e
  exact ((σ.X u).obj (q : Nat)).trans
    ((σ.φ a u hab hb).app_eqv q (x := (⟨C⟩, x)) (y := (⟨D⟩, x)) ⟨hC, ((σ.X a).obj (q : Nat)).refl x⟩)
    (((σ.X u).obj (q : Nat)).symm (σ.unit u hb q ⟨E⟩ _))

theorem pb_comp (i t j : Nat) (hit : i < t) (htj : t < j) (hj : j ≤ m) (q : Nat)
    (c : ((CubeS.{w} i j).obj (q : Nat)).car) (x : ((σ.X (g.f i)).obj (q : Nat)).car)
    (hc : ∀ r, r ≤ q → (c.down t).f r = 1) :
    ((σ.X (g.f j)).obj (q : Nat)).eqv ((pbPhi g σ i j (Nat.le_of_lt (Nat.lt_trans hit htj)) hj).app q (c, x))
      ((pbPhi g σ t j (Nat.le_of_lt htj) hj).app q
        (c, (pbPhi g σ i t (Nat.le_of_lt hit) (Nat.le_trans (Nat.le_of_lt htj) hj)).app q (c, x))) :=
  have htm : t ≤ m := Nat.le_trans (Nat.le_of_lt htj) hj
  have h1 : g.f i ≤ g.f t := dmono g (Nat.le_of_lt hit) htm
  have h2 : g.f t ≤ g.f j := dmono g (Nat.le_of_lt htj) hj
  match Nat.lt_or_ge (g.f i) (g.f t) with
  | .inr hge => compB σ (Nat.le_antisymm h1 hge) _ h2 (g.bound j hj) _ _ _ (cm_right hit htj hj c.down) x
  | .inl hlt => match Nat.lt_or_ge (g.f t) (g.f j) with
    | .inr hge => compC σ (Nat.le_antisymm h2 hge) _ h1 (g.bound j hj) _ _ _ (cm_left htj hj c.down) x
    | .inl hlt' => ((σ.X (g.f j)).obj (q : Nat)).trans
        (σ.comp (g.f i) (g.f t) (g.f j) hlt hlt' (g.bound j hj) q ⟨cm g i j c.down⟩ x
          (fun r hr => cm_at hit htj hr (hc r hr)))
        ((σ.φ (g.f t) (g.f j) _ _).app_eqv q ⟨cm_right hit htj hj c.down,
          (σ.φ (g.f i) (g.f t) _ _).app_eqv q ⟨cm_left htj hj c.down, ((σ.X (g.f i)).obj (q : Nat)).refl x⟩⟩)

/-- the pulled-back simplex g^* σ -/
def pbS : SpX.{w} m where
  X i := σ.X (g.f i)
  kan i hi := σ.kan _ (g.bound i hi)
  φ i j hij hj := pbPhi g σ i j hij hj
  unit i hi q c x := σ.unit (g.f i) (g.bound i hi) q ⟨cm g i i c.down⟩ x
  comp i t j hit htj hj q c x hc := pb_comp g σ i t j hit htj hj q c x hc

end pull

/-- transport of phi along equal vertices -/
theorem phi_transport {n : Nat} (σ : SpX.{w} n) {a a' b b' : Nat} (ea : a = a') (eb : b = b')
    (hab : a ≤ b) (hb : b ≤ n) (hab' : a' ≤ b') (hb' : b' ≤ n) {q : Nat}
    (C C' : Nat → DHom q 1) (hC : CEq a' b' C C') (x : ((σ.X a).obj (q : Nat)).car) :
    ((σ.X b').obj (q : Nat)).eqv (castS (congrArg σ.X eb) ((σ.φ a b hab hb).app q (⟨C⟩, x)))
      ((σ.φ a' b' hab' hb').app q (⟨C'⟩, castS (congrArg σ.X ea) x)) := by
  cases ea; cases eb
  exact (σ.φ a b hab hb).app_eqv q ⟨hC, ((σ.X a).obj (q : Nat)).refl x⟩

/-- the simplicial set S = N^hc(Kan) of spaces -/
def SpS : SSet.{w + 1} where
  obj := fun (n : Nat) => ⟨SpX.{w} n, SpEq, spEq_refl, spEq_symm, spEq_trans⟩
  map g σ := pbS g σ
  map_eqv {_ _} g {_ _} h := match h with
    | ⟨e, he⟩ => ⟨fun i hi => e (g.f i) (g.bound i hi), fun i j hij hj q c x =>
        he (g.f i) (g.f j) (dmono g hij hj) (g.bound j hj) q ⟨cm g i j c.down⟩ x⟩
  map_resp {_ _ g g'} σ e := ⟨fun i hi => congrArg σ.X (e i hi), fun i j hij hj _ c x =>
      phi_transport σ (e i (Nat.le_trans hij hj)) (e j hj) (dmono g hij hj) (g.bound j hj)
        (dmono g' hij hj) (g'.bound j hj) _ _ (fun t _ _ r _ => cm_resp e hj c.down t r) x⟩
  map_id _ σ := ⟨fun _ _ => rfl, fun i j hij hj q c x =>
      (σ.φ i j hij hj).app_eqv q ⟨cm_id c.down, ((σ.X i).obj (q : Nat)).refl x⟩⟩
  map_comp f g σ := ⟨fun _ _ => rfl, fun _ _ _ hj q c x =>
      (σ.φ _ _ _ _).app_eqv q ⟨cm_comp f g hj c.down, ((σ.X _).obj (q : Nat)).refl x⟩⟩

end IC

end Found

#print axioms Found.IC.phiRel_symm
#print axioms Found.IC.phiRel_trans
#print axioms Found.IC.compB
#print axioms Found.IC.compC
#print axioms Found.IC.pb_comp
#print axioms Found.IC.pbS
#print axioms Found.IC.phi_transport
#print axioms Found.IC.SpS
#print axioms Found.IC.spEq_refl
#print axioms Found.IC.spEq_symm
#print axioms Found.IC.spEq_trans
