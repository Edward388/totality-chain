/-
  T153 ((infinity,1)-categories), part 7. found/IC7 — slices: for a diagram
  p : K -> X of simplicial sets, the slice X_/p is the simplicial set whose
  n-simplices are maps Delta^n * K -> X extending p, written out: a simplex
  σ of X_n and, for every m-simplex τ of K, an (n+1+m)-simplex ψ τ of X,
  natural in τ (via the joins id * g), restricting to p τ on the back and to
  σ on the front.  Faces and degeneracies act through the joins δ * id.
  Vertices of X_/p are cones over p; a limit of p is a terminal object of
  X_/p (Joyal, Lurie HTT 1.2.13).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC6

namespace Found

namespace IC

open Simp

universe w

/-- the action of a map of the simplex category on a simplicial set -/
def mp (X : SSet.{w}) {k l : Nat} (g : DHom k l) (x : (X.obj (l : Nat)).car) : (X.obj (k : Nat)).car :=
  X.map (a := (k : Nat)) (b := (l : Nat)) g x

theorem mp_comp (X : SSet.{w}) {k l q : Nat} (f : DHom k l) (g : DHom l q) (x : (X.obj (q : Nat)).car) :
    (X.obj (k : Nat)).eqv (mp X f (mp X g x)) (mp X (dComp f g) x) :=
  (X.obj (k : Nat)).symm (X.map_comp f g x)

theorem mp_resp (X : SSet.{w}) {k l : Nat} {f g : DHom k l} (h : ∀ i, i ≤ k → f.f i = g.f i)
    (x : (X.obj (l : Nat)).car) : (X.obj (k : Nat)).eqv (mp X f x) (mp X g x) :=
  X.map_resp (a := (k : Nat)) (b := (l : Nat)) x h

theorem mp_idl (X : SSet.{w}) {k : Nat} (f : DHom k k) (h : ∀ i, i ≤ k → f.f i = i)
    (x : (X.obj (k : Nat)).car) : (X.obj (k : Nat)).eqv (mp X f x) x :=
  (X.obj (k : Nat)).trans (X.map_resp (a := (k : Nat)) (b := (k : Nat)) (g := Delta.id (k : Nat)) x h)
    (X.map_id _ x)

theorem mp_eqv (X : SSet.{w}) {k l : Nat} (f : DHom k l) {x y : (X.obj (l : Nat)).car}
    (h : (X.obj (l : Nat)).eqv x y) : (X.obj (k : Nat)).eqv (mp X f x) (mp X f y) :=
  X.map_eqv (a := (k : Nat)) (b := (l : Nat)) f h

/-- the back inclusion [m] -> [n+1+m] and the front inclusion [n] -> [n+1+m] -/
def inK (n m : Nat) : DHom m (n + 1 + m) :=
  ⟨fun j => j + (n + 1), fun j _ => Nat.add_le_add_right (Nat.le_succ j) _,
    fun j hj => by rw [Nat.add_comm (n + 1) m]; exact Nat.add_le_add_right hj _⟩
def inD (n m : Nat) : DHom n (n + 1 + m) :=
  ⟨fun i => i, fun _ _ => Nat.le_succ _,
    fun _ hi => Nat.le_trans hi (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ m))⟩

variable {K X : SSet.{w}} (p : PNat K X)

/-- n-simplices of the slice X_/p -/
structure SlS (n : Nat) : Type w where
  σ : (X.obj (n : Nat)).car
  ψ : (m : Nat) → (K.obj (m : Nat)).car → (X.obj (n + 1 + m : Nat)).car
  ψ_eqv : ∀ m {τ τ'}, (K.obj (m : Nat)).eqv τ τ' → (X.obj (n + 1 + m : Nat)).eqv (ψ m τ) (ψ m τ')
  ψ_nat : ∀ {m m'} (g : DHom m' m) τ,
    (X.obj (n + 1 + m' : Nat)).eqv (ψ m' (mp K g τ)) (mp X (J (dId n) g) (ψ m τ))
  ψ_K : ∀ m τ, (X.obj (m : Nat)).eqv (mp X (inK n m) (ψ m τ)) (p.app (m : Nat) τ)
  ψ_D : ∀ m τ, (X.obj (n : Nat)).eqv (mp X (inD n m) (ψ m τ)) σ

variable {p}

def SlS.eqv {n : Nat} (s s' : SlS p n) : Prop :=
  (X.obj (n : Nat)).eqv s.σ s'.σ ∧ ∀ m τ, (X.obj (n + 1 + m : Nat)).eqv (s.ψ m τ) (s'.ψ m τ)

/-- the slice acts on maps of the simplex category through joins δ * id -/
def SlS.act {n' n : Nat} (δ : DHom n' n) (s : SlS p n) : SlS p n' where
  σ := mp X δ s.σ
  ψ m τ := mp X (J δ (dId m)) (s.ψ m τ)
  ψ_eqv m {_ _} h := mp_eqv X _ (s.ψ_eqv m h)
  ψ_nat {m m'} g τ :=
    (X.obj (n' + 1 + m' : Nat)).trans (mp_eqv X _ (s.ψ_nat g τ))
      ((X.obj (n' + 1 + m' : Nat)).trans (mp_comp X _ _ _)
        ((X.obj (n' + 1 + m' : Nat)).trans
          (mp_resp X (fun i hi => (J_comp δ (dId n) (dId m') g i hi).trans
            ((J_resp (x := dComp δ (dId n)) (x' := dComp (dId n') δ) (y := dComp (dId m') g) (y' := dComp g (dId m))
              (fun _ _ => rfl) (fun _ _ => rfl) i hi).trans (J_comp (dId n') δ g (dId m) i hi).symm)) _)
          ((X.obj (n' + 1 + m' : Nat)).symm (mp_comp X _ _ _))))
  ψ_K m τ :=
    (X.obj (m : Nat)).trans (mp_comp X _ _ _)
      ((X.obj (m : Nat)).trans (mp_resp X (g := inK n m) (fun j _ =>
          (jmap_back δ (dId m) j).trans (Nat.add_comm _ _)) _) (s.ψ_K m τ))
  ψ_D m τ :=
    (X.obj (n' : Nat)).trans (mp_comp X _ _ _)
      ((X.obj (n' : Nat)).trans (mp_resp X (g := dComp δ (inD n m)) (fun _ hi =>
          jmap_front δ (dId m) (Nat.lt_succ_of_le hi)) _)
        ((X.obj (n' : Nat)).trans ((X.obj (n' : Nat)).symm (mp_comp X _ _ _)) (mp_eqv X δ (s.ψ_D m τ))))

variable (p)

/-- the slice simplicial set X_/p -/
def Slice : SSet.{w} where
  obj := fun (n : Nat) => ⟨SlS p n, SlS.eqv,
    fun _ => ⟨(X.obj n).refl _, fun m _ => (X.obj (n + 1 + m : Nat)).refl _⟩,
    fun h => ⟨(X.obj _).symm h.1, fun m τ => (X.obj _).symm (h.2 m τ)⟩,
    fun h k => ⟨(X.obj _).trans h.1 k.1, fun m τ => (X.obj _).trans (h.2 m τ) (k.2 m τ)⟩⟩
  map δ s := SlS.act δ s
  map_eqv {_ _} δ {_ _} h := ⟨mp_eqv X δ h.1, fun m τ => mp_eqv X _ (h.2 m τ)⟩
  map_resp {_ _ _ _} s e :=
    ⟨mp_resp X e s.σ, fun m _ => mp_resp X (J_resp (y := dId m) (y' := dId m) e (fun _ _ => rfl)) _⟩
  map_id n s := ⟨X.map_id _ s.σ, fun m _ => mp_idl X _ (J_id n m) _⟩
  map_comp {_ _ _} f g s :=
    ⟨X.map_comp f g s.σ, fun m _ =>
      (X.obj _).trans
        (mp_resp X (f := J (dComp f g) (dId m)) (g := dComp (J f (dId m)) (J g (dId m)))
          (fun i hi => ((J_comp f g (dId m) (dId m) i hi).symm)) _)
        ((X.obj _).symm (mp_comp X _ _ _))⟩

/-- cones over p: vertices of the slice -/
abbrev Cone := (V (Slice p)).car

/-- limits of p: terminal objects of the slice (Joyal) -/
def IsLimit (c : Cone p) : Prop := Term (X := Slice p) c

def HasLimit : Prop := ∃ c : Cone p, IsLimit p c

/-- edges into a limit cone are all homotopic -/
theorem limit_hty {c : Cone p} (hc : IsLimit p c) {x : Cone p} (f g : Mor (X := Slice p) x c) : Hty f g :=
  term_hty hc f g

/-- when the slice is a quasi-category, limits are unique up to equivalence -/
theorem limit_unique (hQs : Quasi (Slice p)) (c2s : (h : Horn (Slice p) 0 1) → { σ // Fills h σ })
    {c c' : Cone p} (hc : IsLimit p c) (hc' : IsLimit p c') : ∃ f : Mor (X := Slice p) c c', IsEquiv c2s hQs f :=
  term_unique hQs c2s hc hc'

end IC

end Found

#print axioms Found.IC.SlS.act
#print axioms Found.IC.Slice
#print axioms Found.IC.limit_hty
#print axioms Found.IC.limit_unique
#print axioms Found.IC.mp_comp
#print axioms Found.IC.mp_resp
#print axioms Found.IC.mp_idl
#print axioms Found.IC.mp_eqv
