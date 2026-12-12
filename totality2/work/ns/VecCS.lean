/-
  ns/VecCS.lean — T37 cycle 938 (goal G624b, piece 1): Cauchy–Schwarz for double sums of dot products of 3-vectors,
  over any commutative ring with a nonnegative cone (ℚ included):
    (Σ_{p∈l} Σ_{q∈l} X_pq · Y_pq)² ≤ (Σ_p Σ_q |X_pq|²) (Σ_p Σ_q |Y_pq|²)
  via lib/CauchySchwarz on the list of all component pairs.

  Lean 4 core plus ns/ForceBound (pos, le_of_cs, sC_app), ns/QuadBound (sA_app, sB_app), lib/CauchySchwarz.
-/
import ns.ForceBound

namespace VecCS
open DetChain NSChain LibRing LibCS FourierGalerkin QuadBound ForceBound

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

def trip (X Y : V3 R) : List (R × R) := [(X.x, Y.x), (X.y, Y.y), (X.z, Y.z)]

def vrow (X Y : I → I → V3 R) (p : I) : List I → List (R × R)
  | [] => []
  | q :: m => trip (X p q) (Y p q) ++ vrow X Y p m

def vgrid (X Y : I → I → V3 R) (l : List I) : List I → List (R × R)
  | [] => []
  | p :: m => vrow X Y p l ++ vgrid X Y l m

theorem sA_trip (X Y : V3 R) : sA K (trip X Y) = dot3 K X X := by
  show K.add (K.mul X.x X.x) (K.add (K.mul X.y X.y) (K.add (K.mul X.z X.z) K.zero)) = dot3 K X X
  unfold dot3; lib_ring
theorem sB_trip (X Y : V3 R) : sB K (trip X Y) = dot3 K Y Y := by
  show K.add (K.mul Y.x Y.x) (K.add (K.mul Y.y Y.y) (K.add (K.mul Y.z Y.z) K.zero)) = dot3 K Y Y
  unfold dot3; lib_ring
theorem sC_trip (X Y : V3 R) : sC K (trip X Y) = dot3 K X Y := by
  show K.add (K.mul X.x Y.x) (K.add (K.mul X.y Y.y) (K.add (K.mul X.z Y.z) K.zero)) = dot3 K X Y
  unfold dot3; lib_ring

theorem sA_vrow (X Y : I → I → V3 R) (p : I) : ∀ m, sA K (vrow X Y p m) = lsum K (fun q => dot3 K (X p q) (X p q)) m
  | [] => rfl
  | q :: m => by
    show sA K (trip (X p q) (Y p q) ++ vrow X Y p m) = _
    rw [sA_app, sA_trip, sA_vrow X Y p m]; rfl
theorem sB_vrow (X Y : I → I → V3 R) (p : I) : ∀ m, sB K (vrow X Y p m) = lsum K (fun q => dot3 K (Y p q) (Y p q)) m
  | [] => rfl
  | q :: m => by
    show sB K (trip (X p q) (Y p q) ++ vrow X Y p m) = _
    rw [sB_app, sB_trip, sB_vrow X Y p m]; rfl
theorem sC_vrow (X Y : I → I → V3 R) (p : I) : ∀ m, sC K (vrow X Y p m) = lsum K (fun q => dot3 K (X p q) (Y p q)) m
  | [] => rfl
  | q :: m => by
    show sC K (trip (X p q) (Y p q) ++ vrow X Y p m) = _
    rw [sC_app, sC_trip, sC_vrow X Y p m]; rfl

theorem sA_vgrid (X Y : I → I → V3 R) (l : List I) : ∀ m,
    sA K (vgrid X Y l m) = lsum K (fun p => lsum K (fun q => dot3 K (X p q) (X p q)) l) m
  | [] => rfl
  | p :: m => by
    show sA K (vrow X Y p l ++ vgrid X Y l m) = _
    rw [sA_app, sA_vrow, sA_vgrid X Y l m]; rfl
theorem sB_vgrid (X Y : I → I → V3 R) (l : List I) : ∀ m,
    sB K (vgrid X Y l m) = lsum K (fun p => lsum K (fun q => dot3 K (Y p q) (Y p q)) l) m
  | [] => rfl
  | p :: m => by
    show sB K (vrow X Y p l ++ vgrid X Y l m) = _
    rw [sB_app, sB_vrow, sB_vgrid X Y l m]; rfl
theorem sC_vgrid (X Y : I → I → V3 R) (l : List I) : ∀ m,
    sC K (vgrid X Y l m) = lsum K (fun p => lsum K (fun q => dot3 K (X p q) (Y p q)) l) m
  | [] => rfl
  | p :: m => by
    show sC K (vrow X Y p l ++ vgrid X Y l m) = _
    rw [sC_app, sC_vrow, sC_vgrid X Y l m]; rfl

theorem vec_double_cs (X Y : I → I → V3 R) (l : List I) :
    Le K P (K.mul (lsum K (fun p => lsum K (fun q => dot3 K (X p q) (Y p q)) l) l)
        (lsum K (fun p => lsum K (fun q => dot3 K (X p q) (Y p q)) l) l))
      (K.mul (lsum K (fun p => lsum K (fun q => dot3 K (X p q) (X p q)) l) l)
        (lsum K (fun p => lsum K (fun q => dot3 K (Y p q) (Y p q)) l) l)) := by
  have cs := cauchy_schwarz K (pos K P) (vgrid X Y l l)
  rw [sA_vgrid, sB_vgrid, sC_vgrid] at cs
  exact le_of_cs K P _ _ _ cs

end Gen

end VecCS

#print axioms VecCS.sA_vgrid
#print axioms VecCS.sB_vgrid
#print axioms VecCS.sC_vgrid
#print axioms VecCS.vec_double_cs
