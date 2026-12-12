/-
  ns/ForceBound.lean — T37 cycle 901 (goal G592c, first piece): Cauchy–Schwarz in the two forms the Galerkin force
  bound needs, over any commutative ring with a nonnegative cone (ℚ included):
    dot3_cs     (a·b)² ≤ |a|² |b|²                                      (3-vectors)
    double_cs   (Σ_{p∈l} Σ_{q∈l} f g)² ≤ (Σ_p Σ_q f²)(Σ_p Σ_q g²)        (double sums over a mode list)
  via lib/CauchySchwarz on explicit lists of pairs.

  Lean 4 core plus lib/CauchySchwarz (sA, sB, sC, cauchy_schwarz), ns/QuadBound (sA_app, sB_app), NSChain (lsum, Le).
-/
import ns.QuadBound
import ns.FourierGalerkin
import ns.GalerkinForce

namespace ForceBound
open DetChain NSChain LibRing LibCS FourierGalerkin QuadBound GalerkinForce DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

def pos : Pos K := ⟨P.nn, P.nn_sq, P.nn_add, P.nn_mul, P.nn_zero⟩

theorem le_of_cs (A B C : R) (h : P.nn (sub K (K.mul A B) (K.mul C C))) : Le K P (K.mul C C) (K.mul A B) :=
  ⟨_, h, by unfold sub; lib_ring⟩

theorem dot3_cs (a b : V3 R) : Le K P (K.mul (dot3 K a b) (dot3 K a b)) (K.mul (dot3 K a a) (dot3 K b b)) := by
  have cs := cauchy_schwarz K (pos K P) [(a.x, b.x), (a.y, b.y), (a.z, b.z)]
  have eA : sA K [(a.x, b.x), (a.y, b.y), (a.z, b.z)] = dot3 K a a := by
    show K.add (K.mul a.x a.x) (K.add (K.mul a.y a.y) (K.add (K.mul a.z a.z) K.zero)) = dot3 K a a
    unfold dot3; lib_ring
  have eB : sB K [(a.x, b.x), (a.y, b.y), (a.z, b.z)] = dot3 K b b := by
    show K.add (K.mul b.x b.x) (K.add (K.mul b.y b.y) (K.add (K.mul b.z b.z) K.zero)) = dot3 K b b
    unfold dot3; lib_ring
  have eC : sC K [(a.x, b.x), (a.y, b.y), (a.z, b.z)] = dot3 K a b := by
    show K.add (K.mul a.x b.x) (K.add (K.mul a.y b.y) (K.add (K.mul a.z b.z) K.zero)) = dot3 K a b
    unfold dot3; lib_ring
  rw [eA, eB, eC] at cs
  exact le_of_cs K P _ _ _ cs

def prow (f g : I → I → R) (p : I) : List I → List (R × R)
  | [] => []
  | q :: m => (f p q, g p q) :: prow f g p m

def pgrid (f g : I → I → R) (l : List I) : List I → List (R × R)
  | [] => []
  | p :: m => prow f g p l ++ pgrid f g l m

theorem sA_prow (f g : I → I → R) (p : I) : ∀ m, sA K (prow f g p m) = lsum K (fun q => K.mul (f p q) (f p q)) m
  | [] => rfl
  | q :: m => by
    show K.add (K.mul (f p q) (f p q)) (sA K (prow f g p m)) = _
    rw [sA_prow f g p m]; rfl

theorem sB_prow (f g : I → I → R) (p : I) : ∀ m, sB K (prow f g p m) = lsum K (fun q => K.mul (g p q) (g p q)) m
  | [] => rfl
  | q :: m => by
    show K.add (K.mul (g p q) (g p q)) (sB K (prow f g p m)) = _
    rw [sB_prow f g p m]; rfl

theorem sC_prow (f g : I → I → R) (p : I) : ∀ m, sC K (prow f g p m) = lsum K (fun q => K.mul (f p q) (g p q)) m
  | [] => rfl
  | q :: m => by
    show K.add (K.mul (f p q) (g p q)) (sC K (prow f g p m)) = _
    rw [sC_prow f g p m]; rfl

theorem sC_app : ∀ l1 l2 : List (R × R), sC K (l1 ++ l2) = K.add (sC K l1) (sC K l2)
  | [], l2 => (K.zero_add _).symm
  | p :: l1, l2 => by
    show K.add (K.mul p.1 p.2) (sC K (l1 ++ l2)) = K.add (K.add (K.mul p.1 p.2) (sC K l1)) (sC K l2)
    rw [sC_app l1 l2, K.add_assoc]

theorem sA_grid (f g : I → I → R) (l : List I) : ∀ m,
    sA K (pgrid f g l m) = lsum K (fun p => lsum K (fun q => K.mul (f p q) (f p q)) l) m
  | [] => rfl
  | p :: m => by
    show sA K (prow f g p l ++ pgrid f g l m) = _
    rw [sA_app, sA_prow, sA_grid f g l m]; rfl

theorem sB_grid (f g : I → I → R) (l : List I) : ∀ m,
    sB K (pgrid f g l m) = lsum K (fun p => lsum K (fun q => K.mul (g p q) (g p q)) l) m
  | [] => rfl
  | p :: m => by
    show sB K (prow f g p l ++ pgrid f g l m) = _
    rw [sB_app, sB_prow, sB_grid f g l m]; rfl

theorem sC_grid (f g : I → I → R) (l : List I) : ∀ m,
    sC K (pgrid f g l m) = lsum K (fun p => lsum K (fun q => K.mul (f p q) (g p q)) l) m
  | [] => rfl
  | p :: m => by
    show sC K (prow f g p l ++ pgrid f g l m) = _
    rw [sC_app, sC_prow, sC_grid f g l m]; rfl

theorem double_cs (f g : I → I → R) (l : List I) :
    Le K P (K.mul (lsum K (fun p => lsum K (fun q => K.mul (f p q) (g p q)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (f p q) (g p q)) l) l))
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (f p q) (f p q)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (g p q) (g p q)) l) l)) := by
  have cs := cauchy_schwarz K (pos K P) (pgrid f g l l)
  rw [sA_grid, sB_grid, sC_grid] at cs
  exact le_of_cs K P _ _ _ cs

theorem sum3_split (l : List I) (Acoef : R) (vx vy vz : I → R) :
    K.add (K.add (K.mul Acoef (lsum K (fun _ => lsum K (fun q => K.mul (vx q) (vx q)) l) l))
      (K.mul Acoef (lsum K (fun _ => lsum K (fun q => K.mul (vy q) (vy q)) l) l)))
      (K.mul Acoef (lsum K (fun _ => lsum K (fun q => K.mul (vz q) (vz q)) l) l))
    = K.mul Acoef (lsum K (fun _ => lsum K (fun q =>
        K.add (K.add (K.mul (vx q) (vx q)) (K.mul (vy q) (vy q))) (K.mul (vz q) (vz q))) l) l) := by
  rw [← K.distrib, ← K.distrib, ← lsum_add, ← lsum_add]
  congr 1
  apply lsum_ext; intro p
  rw [← lsum_add, ← lsum_add]

/-- |N_r|² ≤ (Σ_p Σ_q c(p,q,r)²) · (Σ_p Σ_q |v_q|²). -/
theorem force_sq (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I) :
    Le K P (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (coef K δ ι k u p q r)) l) l)
        (lsum K (fun _ => lsum K (fun q => dot3 K (v q) (v q)) l) l)) := by
  have cx := double_cs K P (fun p q => coef K δ ι k u p q r) (fun _ q => (v q).x) l
  have cy := double_cs K P (fun p q => coef K δ ι k u p q r) (fun _ q => (v q).y) l
  have cz := double_cs K P (fun p q => coef K δ ι k u p q r) (fun _ q => (v q).z) l
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  rw [sum3_split K l _ (fun q => (v q).x) (fun q => (v q).y) (fun q => (v q).z)] at s
  exact s

theorem lsum_le (f g : I → R) (h : ∀ i, Le K P (f i) (g i)) : ∀ l : List I, Le K P (lsum K f l) (lsum K g l)
  | [] => le_refl' K P _
  | i :: l => le_add' K P _ _ _ _ (h i) (lsum_le f g h l)

theorem lsum_nn (f : I → R) (h : ∀ i, P.nn (f i)) : ∀ l : List I, P.nn (lsum K f l)
  | [] => P.nn_zero
  | i :: l => P.nn_add _ _ (h i) (lsum_nn f h l)

theorem dot3_nn (a : V3 R) : P.nn (dot3 K a a) :=
  P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _)

/-- c(p,q,r)² ≤ ι² |u_p|² |k_q|² for a triad indicator δ ∈ {0, 1}. -/
theorem coef_sq (δ : I → I → I → R) (ι : R) (k u : I → V3 R) (p q r : I)
    (hδ : δ p q r = K.zero ∨ δ p q r = K.one) :
    Le K P (K.mul (coef K δ ι k u p q r) (coef K δ ι k u p q r))
      (K.mul (K.mul ι ι) (K.mul (dot3 K (u p) (u p)) (dot3 K (k q) (k q)))) := by
  unfold coef
  cases hδ with
  | inl h0 =>
    rw [h0]
    refine ⟨K.mul (K.mul ι ι) (K.mul (dot3 K (u p) (u p)) (dot3 K (k q) (k q))),
      P.nn_mul _ _ (P.nn_sq ι) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _)), ?_⟩
    generalize dot3 K (u p) (k q) = w
    generalize K.mul (K.mul ι ι) (K.mul (dot3 K (u p) (u p)) (dot3 K (k q) (k q))) = z
    lib_ring
  | inr h1 =>
    rw [h1]
    have cs := dot3_cs K P (u p) (k q)
    have l := le_mul_nn K P (K.mul ι ι) _ _ (P.nn_sq ι) cs
    cases l with
    | intro d hd =>
      refine ⟨d, hd.1, Eq.trans ?_ hd.2⟩
      generalize dot3 K (u p) (k q) = w
      lib_ring

theorem double_factor (l : List I) (c : R) (a b : I → R) :
    lsum K (fun p => lsum K (fun q => K.mul c (K.mul (a p) (b q))) l) l
      = K.mul c (K.mul (lsum K a l) (lsum K b l)) := by
  have e1 : ∀ p, lsum K (fun q => K.mul c (K.mul (a p) (b q))) l = K.mul (K.mul c (a p)) (lsum K b l) := by
    intro p
    rw [← lsum_mul_left]
    apply lsum_ext; intro q; lib_ring
  rw [lsum_ext K _ _ e1 l]
  have e2 : lsum K (fun p => K.mul (K.mul c (a p)) (lsum K b l)) l
      = lsum K (fun p => K.mul (K.mul c (lsum K b l)) (a p)) l := lsum_ext K _ _ (fun p => by lib_ring) l
  rw [e2, lsum_mul_left]; lib_ring

/-- |N_r|² ≤ ι² (Σ_p |u_p|²)(Σ_q |k_q|²) · Σ_p Σ_q |v_q|². -/
theorem force_mode (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I)
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) :
    Le K P (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))
      (K.mul (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => dot3 K (u p) (u p)) l) (lsum K (fun q => dot3 K (k q) (k q)) l)))
        (lsum K (fun _ => lsum K (fun q => dot3 K (v q) (v q)) l) l)) := by
  have hc := lsum_le K P _ _ (fun p => lsum_le K P _ _ (fun q => coef_sq K P δ ι k u p q r (hδ p q r)) l) l
  rw [double_factor K l (K.mul ι ι) (fun p => dot3 K (u p) (u p)) (fun q => dot3 K (k q) (k q))] at hc
  have hv : P.nn (lsum K (fun _ => lsum K (fun q => dot3 K (v q) (v q)) l) l) :=
    lsum_nn K P _ (fun _ => lsum_nn K P _ (fun q => dot3_nn K P (v q)) l) l
  have m := le_mul_nn K P _ _ _ hv hc
  rw [K.mul_comm _ (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (coef K δ ι k u p q r)) l) l),
    K.mul_comm (lsum K (fun _ => lsum K (fun q => dot3 K (v q) (v q)) l) l)] at m
  exact le_trans' K P _ _ _ (force_sq K P l δ ι k u v r) m

end Gen

end ForceBound

#print axioms ForceBound.dot3_cs
#print axioms ForceBound.sA_grid
#print axioms ForceBound.sB_grid
#print axioms ForceBound.sC_grid
#print axioms ForceBound.double_cs
#print axioms ForceBound.sum3_split
#print axioms ForceBound.force_sq
#print axioms ForceBound.lsum_le
#print axioms ForceBound.coef_sq
#print axioms ForceBound.double_factor
#print axioms ForceBound.force_mode
