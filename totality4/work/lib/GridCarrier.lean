/-
  lib/GridCarrier.lean — T46 shared library: the carrier of the Eilenberg–Zilber homotopy (agent1 SC S4e, Künneth).
  GT A B τ: τ is a monotone path of grid points pr x y (x from A, y from B, both read left to right, repeats allowed).
  For σ in X × Y every list on which the homotopy Hs of lib/EZAWHtpy evaluates θ is such a path in
  (p1 σ) × (p2 σ), i.e. a simplex of the product: Hs only reads θ on the product.
    Sub, sub_take, sub_drop, sub_del   sublists
    gt_mono            paths in a sub-grid are paths in the grid
    walk_gt            shuffle walks are grid paths
    ezaw_local         (EZ ∘ AW)^* θ (σ) only reads θ on grid paths of σ
    hs_local           generic: the cone homotopy keeps any carrier closed under faces and coning
    grid_carrier       Hs n θ σ only reads θ on grid paths of σ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZAWHtpy

namespace LibGridCarrier
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign LibEZCobAux LibAWCob LibEZAWCob LibAcycHtpy
  LibSimpCochainMap LibConeVertex

/-- sublists. -/
inductive Sub : List Nat → List Nat → Prop
  | nil (l : List Nat) : Sub [] l
  | cons (x : Nat) {l m : List Nat} : Sub l m → Sub (x :: l) (x :: m)
  | skip (x : Nat) {l m : List Nat} : Sub l m → Sub l (x :: m)

theorem sub_refl : ∀ l : List Nat, Sub l l
  | [] => Sub.nil []
  | x :: l => Sub.cons x (sub_refl l)

theorem sub_take : ∀ (k : Nat) (l : List Nat), Sub (l.take k) l
  | 0, l => Sub.nil l
  | _ + 1, [] => Sub.nil []
  | k + 1, x :: l => Sub.cons x (sub_take k l)

theorem sub_drop : ∀ (k : Nat) (l : List Nat), Sub (l.drop k) l
  | 0, l => sub_refl l
  | _ + 1, [] => Sub.nil []
  | k + 1, x :: l => Sub.skip x (sub_drop k l)

theorem sub_del : ∀ (l : List Nat) (i : Nat), Sub (del l i) l
  | [], _ => Sub.nil []
  | x :: l, 0 => Sub.skip x (sub_refl l)
  | x :: l, i + 1 => Sub.cons x (sub_del l i)

variable (pr : Nat → Nat → Nat)

/-- monotone grid paths. -/
inductive GT : List Nat → List Nat → List Nat → Prop
  | nil (A B : List Nat) : GT A B []
  | here (x : Nat) (A : List Nat) (y : Nat) (B τ : List Nat) : GT (x :: A) (y :: B) τ → GT (x :: A) (y :: B) (pr x y :: τ)
  | dropA (x : Nat) (A B τ : List Nat) : GT A B τ → GT (x :: A) B τ
  | dropB (A : List Nat) (y : Nat) (B τ : List Nat) : GT A B τ → GT A (y :: B) τ

theorem gt_nilA : ∀ {A B τ : List Nat}, GT pr A B τ → A = [] → τ = []
  | _, _, _, GT.nil _ _, _ => rfl
  | _, _, _, GT.here _ _ _ _ _ _, h => nomatch h
  | _, _, _, GT.dropA _ _ _ _ _, h => nomatch h
  | _, _, _, GT.dropB _ _ _ _ g, h => gt_nilA g h

theorem gt_nilB : ∀ {A B τ : List Nat}, GT pr A B τ → B = [] → τ = []
  | _, _, _, GT.nil _ _, _ => rfl
  | _, _, _, GT.here _ _ _ _ _ _, h => nomatch h
  | _, _, _, GT.dropA _ _ _ _ g, h => gt_nilB g h
  | _, _, _, GT.dropB _ _ _ _ _, h => nomatch h

theorem gt_consA (x : Nat) (l m : List Nat) (ihs : ∀ B τ, GT pr l B τ → GT pr m B τ) :
    ∀ {A B τ : List Nat}, GT pr A B τ → A = x :: l → GT pr (x :: m) B τ
  | _, _, _, GT.nil _ B, _ => GT.nil (x :: m) B
  | _, _, _, GT.here x' A y B τ g, h => by
    injection h with h1 h2
    subst h1; subst h2
    exact GT.here x' m y B τ (gt_consA x' A m ihs g rfl)
  | _, _, _, GT.dropA x' A B τ g, h => by
    injection h with h1 h2
    subst h1; subst h2
    exact GT.dropA x' m B τ (ihs B τ g)
  | _, _, _, GT.dropB A y B τ g, h => GT.dropB (x :: m) y B τ (gt_consA x l m ihs g h)

theorem gt_monoA : ∀ {A' A : List Nat}, Sub A' A → ∀ B τ, GT pr A' B τ → GT pr A B τ
  | _, A, Sub.nil _, B, τ, g => by rw [gt_nilA pr g rfl]; exact GT.nil A B
  | _, _, Sub.cons x hs, B, τ, g => gt_consA pr x _ _ (gt_monoA hs) g rfl
  | _, _, Sub.skip x hs, B, τ, g => GT.dropA x _ B τ (gt_monoA hs B τ g)

theorem gt_consB (y : Nat) (l m : List Nat) (ihs : ∀ A τ, GT pr A l τ → GT pr A m τ) :
    ∀ {A B τ : List Nat}, GT pr A B τ → B = y :: l → GT pr A (y :: m) τ
  | _, _, _, GT.nil A _, _ => GT.nil A (y :: m)
  | _, _, _, GT.here x A y' B τ g, h => by
    injection h with h1 h2
    subst h1; subst h2
    exact GT.here x A y' m τ (gt_consB y' B m ihs g rfl)
  | _, _, _, GT.dropA x A B τ g, h => GT.dropA x A (y :: m) τ (gt_consB y l m ihs g h)
  | _, _, _, GT.dropB A y' B τ g, h => by
    injection h with h1 h2
    subst h1; subst h2
    exact GT.dropB A y' m τ (ihs A τ g)

theorem gt_monoB : ∀ {B' B : List Nat}, Sub B' B → ∀ A τ, GT pr A B' τ → GT pr A B τ
  | _, B, Sub.nil _, A, τ, g => by rw [gt_nilB pr g rfl]; exact GT.nil A B
  | _, _, Sub.cons y hs, A, τ, g => gt_consB pr y _ _ (gt_monoB hs) g rfl
  | _, _, Sub.skip y hs, A, τ, g => GT.dropB A y _ τ (gt_monoB hs A τ g)

/-- **paths in a sub-grid are paths in the grid.** -/
theorem gt_mono {A' A B' B τ : List Nat} (ha : Sub A' A) (hb : Sub B' B) (g : GT pr A' B' τ) : GT pr A B τ :=
  gt_monoB pr hb A τ (gt_monoA pr ha B' τ g)

/-- shuffle walks are grid paths. -/
theorem walk_gt : ∀ (a b : List Nat) (w : List Bool), GT pr a b (walk pr a b w)
  | [], b, w => by
    cases b with
    | nil => cases w with
      | nil => exact GT.nil _ _
      | cons t w => cases t <;> exact GT.nil _ _
    | cons y b => cases w with
      | nil => exact GT.nil _ _
      | cons t w => cases t <;> exact GT.nil _ _
  | _ :: _, [], w => by
    cases w with
    | nil => exact GT.nil _ []
    | cons t w => cases t <;> exact GT.nil _ []
  | x :: a, y :: b, [] => GT.here x a y b [] (GT.nil _ _)
  | x :: a, y :: b, true :: w => GT.here x a y b _ (GT.dropA x a (y :: b) _ (walk_gt a (y :: b) w))
  | x :: a, y :: b, false :: w => GT.here x a y b _ (GT.dropB (x :: a) y b _ (walk_gt (x :: a) b w))

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

/-- the carrier of σ: grid paths in (p1 σ) × (p2 σ). -/
def Car (σ τ : List Nat) : Prop := GT pr (σ.map p1) (σ.map p2) τ

/-- **(EZ ∘ AW)^* only reads θ on the carrier.** -/
theorem ezaw_local (n : Nat) (f g : List Nat → R) (σ : List Nat) (h : ∀ τ, Car pr p1 p2 σ τ → f τ = g τ) :
    ezawP K pr p1 p2 n f σ = ezawP K pr p1 p2 n g σ :=
  sum_ext (toSemi K) _ _ (fun (e : Nat × Nat) => sum_ext (toSemi K) _ _ (fun w => by
    show K.mul (ssg K w) (f (walk pr ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1) w))
      = K.mul (ssg K w) (g (walk pr ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1) w))
    rw [h _ (gt_mono pr (sub_take _ _) (sub_drop _ _) (walk_gt pr _ _ w))]) _) _

/-- generic carrier lemma for the cone homotopy. -/
theorem hs_local (Ts : Nat → (List Nat → R) → List Nat → R) (vtx : List Nat → Nat) (C : List Nat → List Nat → Prop)
    (hT : ∀ n (f g : List Nat → R) σ, (∀ τ, C σ τ → f τ = g τ) → Ts n f σ = Ts n g σ)
    (hface : ∀ σ i τ, C (del σ i) τ → C σ τ) (hcone : ∀ s σ τ, C (s :: σ) τ → C (s :: σ) (vtx (s :: σ) :: τ)) (hself : ∀ σ, C σ σ) :
    ∀ n (f g : List Nat → R) σ, σ.length = n + 1 → (∀ τ, C σ τ → f τ = g τ) → Hs K Ts vtx n f σ = Hs K Ts vtx n g σ
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, [], hl, _ => nomatch hl
  | n + 1, f, g, s :: σ0, hl, h => by
    generalize hσ : s :: σ0 = σ at hl h ⊢
    have hv : ∀ τ, C σ τ → hc (vtx σ) f τ = hc (vtx σ) g τ := fun τ hτ => by
      subst hσ; exact h _ (hcone s σ0 τ hτ)
    show sub K (sub K (Ts (n + 1) (hc (vtx σ) f) σ) (hc (vtx σ) f σ))
        (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) f) (del σ i))) (rng (n + 2)))
      = sub K (sub K (Ts (n + 1) (hc (vtx σ) g) σ) (hc (vtx σ) g σ))
        (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) g) (del σ i))) (rng (n + 2)))
    rw [hT (n + 1) _ _ σ hv, hv σ (hself σ)]
    rw [sum_ext_lt K _ (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) g) (del σ i))) (n + 2)
      (fun i hi => by
        have hl' : (del σ i).length = n + 1 := Nat.succ.inj ((len_del σ i (by rw [hl]; exact hi)).trans hl)
        rw [hs_local Ts vtx C hT hface hcone hself n _ _ (del σ i) hl' (fun τ hτ => hv τ (hface σ i τ hτ))])]

/-- the cone vertex of σ in the product: its first vertex, read through pr. -/
def gv : List Nat → Nat
  | [] => 0
  | s :: _ => pr (p1 s) (p2 s)

theorem car_self (hpr : ∀ v, pr (p1 v) (p2 v) = v) : ∀ σ, Car pr p1 p2 σ σ
  | [] => GT.nil _ _
  | s :: σ => by
    have g : GT pr (p1 s :: σ.map p1) (p2 s :: σ.map p2) (pr (p1 s) (p2 s) :: σ) :=
      GT.here _ _ _ _ _ (GT.dropA _ _ _ _ (GT.dropB _ _ _ _ (car_self hpr σ)))
    rw [hpr s] at g
    exact g

/-- **grid carrier**: Hs n θ σ (cone vertex = first vertex) only reads θ on grid paths of σ. -/
theorem grid_carrier (hpr : ∀ v, pr (p1 v) (p2 v) = v) (n : Nat) (f g : List Nat → R) (σ : List Nat) (hσ : σ.length = n + 1)
    (h : ∀ τ, Car pr p1 p2 σ τ → f τ = g τ) :
    Hs K (ezawP K pr p1 p2) (gv pr p1 p2) n f σ = Hs K (ezawP K pr p1 p2) (gv pr p1 p2) n g σ :=
  hs_local K (ezawP K pr p1 p2) (gv pr p1 p2) (Car pr p1 p2)
    (fun m f' g' σ' h' => ezaw_local pr K p1 p2 m f' g' σ' h')
    (fun σ' i τ hτ => by
      have e1 : (del σ' i).map p1 = del (σ'.map p1) i := (del_map p1 σ' i).symm
      have e2 : (del σ' i).map p2 = del (σ'.map p2) i := (del_map p2 σ' i).symm
      have hτ' : GT pr (del (σ'.map p1) i) (del (σ'.map p2) i) τ := by
        have hh : GT pr ((del σ' i).map p1) ((del σ' i).map p2) τ := hτ
        rw [e1, e2] at hh; exact hh
      exact gt_mono pr (sub_del _ i) (sub_del _ i) hτ')
    (fun s σ' τ hτ => GT.here _ _ _ _ τ hτ)
    (car_self pr p1 p2 hpr) n f g σ hσ h

end LibGridCarrier

#print axioms LibGridCarrier.sub_take
#print axioms LibGridCarrier.sub_drop
#print axioms LibGridCarrier.sub_del
#print axioms LibGridCarrier.gt_mono
#print axioms LibGridCarrier.walk_gt
#print axioms LibGridCarrier.ezaw_local
#print axioms LibGridCarrier.hs_local
#print axioms LibGridCarrier.grid_carrier
