/-
  ns/InterpModes.lean — T37 cycle 1728 (goal G850d): the continuous-time interpolation for the Galerkin scheme
  itself, with the mode-sum norm N(v) = Σ_r |v_r|² of GlobalHolder. For the interpolant
  u_r(k + θ) = a_{k,r} + θ(a_{k+1,r} − a_{k,r}) and θ + e = 1, θ' + e' = 1 (all ≥ 0): if N(a_{k+1} − a_k) ≤ G,
  N(a_{k+j+2} − a_{k+j+1}) ≤ G and N(a_{k+j+1} − a_{k+1}) ≤ M then
      N(u(k + 1 + j + θ') − u(k + θ)) ≤ 3(eG + M + θ'G).
  Per component the difference is e(a₁ − a₀) + (b₀ − a₁) + θ'(b₁ − b₀) (θ = 1 − e), then (x + y + z)² ≤ 3(x² + y² + z²)
  and the sum over modes. Over any cone; Lean 4 core, hand proofs, no axioms.
-/
import ns.InterpCross
import ns.ForceBound
import ns.EnstDiff

namespace InterpModes
open DetChain NSChain LibRing FourierGalerkin InterpStep InterpCross

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- The interpolant at k + θ, mode r. -/
def interp3 (a : Nat → I → V3 R) (k : Nat) (θ : R) (r : I) : V3 R :=
  ⟨K.add (a k r).x (K.mul θ (sub K (a (k + 1) r).x (a k r).x)),
   K.add (a k r).y (K.mul θ (sub K (a (k + 1) r).y (a k r).y)),
   K.add (a k r).z (K.mul θ (sub K (a (k + 1) r).z (a k r).z))⟩

def nq (l : List I) (v : I → V3 R) : R := lsum K (fun r => dot3 K (v r) (v r)) l

def sq (x : R) : R := K.mul x x

/-- One coordinate. -/
theorem comp_bound (α0 α1 β0 β1 θ e θ' : R) (hθe : K.add θ e = K.one) :
    Le K P (sq K (sub K (K.add β0 (K.mul θ' (sub K β1 β0))) (K.add α0 (K.mul θ (sub K α1 α0)))))
      (K.mul (three K) (K.add (K.mul (K.mul e e) (sq K (sub K α1 α0)))
        (K.add (sq K (sub K β0 α1)) (K.mul (K.mul θ' θ') (sq K (sub K β1 β0)))))) := by
  have hθv : θ = sub K K.one e := by rw [← hθe]; lib_ring
  have e1 : sub K (K.add β0 (K.mul θ' (sub K β1 β0))) (K.add α0 (K.mul θ (sub K α1 α0)))
      = K.add (K.mul e (sub K α1 α0)) (K.add (sub K β0 α1) (K.mul θ' (sub K β1 β0))) := by
    rw [hθv]; lib_ring
  have e2 : K.mul (three K) (K.add (K.mul (K.mul e e) (sq K (sub K α1 α0)))
        (K.add (sq K (sub K β0 α1)) (K.mul (K.mul θ' θ') (sq K (sub K β1 β0)))))
      = K.mul (three K) (K.add (K.mul (K.mul e (sub K α1 α0)) (K.mul e (sub K α1 α0)))
        (K.add (K.mul (sub K β0 α1) (sub K β0 α1)) (K.mul (K.mul θ' (sub K β1 β0)) (K.mul θ' (sub K β1 β0))))) := by
    unfold sq; lib_ring
  unfold sq at e2 ⊢
  rw [e1, e2]
  exact three_sq K P _ _ _

theorem regroup (xa ya za xb yb zb xc yc zc e θ' : R) :
    K.add (K.add (K.mul (three K) (K.add (K.mul (K.mul e e) xa) (K.add xb (K.mul (K.mul θ' θ') xc))))
        (K.mul (three K) (K.add (K.mul (K.mul e e) ya) (K.add yb (K.mul (K.mul θ' θ') yc)))))
      (K.mul (three K) (K.add (K.mul (K.mul e e) za) (K.add zb (K.mul (K.mul θ' θ') zc))))
    = K.mul (three K) (K.add (K.mul (K.mul e e) (K.add (K.add xa ya) za))
        (K.add (K.add (K.add xb yb) zb) (K.mul (K.mul θ' θ') (K.add (K.add xc yc) zc)))) := by
  lib_ring

/-- One mode. -/
theorem mode_bound (A0 A1 B0 B1 : V3 R) (θ e θ' : R) (hθe : K.add θ e = K.one) :
    Le K P (dot3 K (EnstDiff.sub3 K
        (⟨K.add B0.x (K.mul θ' (sub K B1.x B0.x)), K.add B0.y (K.mul θ' (sub K B1.y B0.y)), K.add B0.z (K.mul θ' (sub K B1.z B0.z))⟩ : V3 R)
        (⟨K.add A0.x (K.mul θ (sub K A1.x A0.x)), K.add A0.y (K.mul θ (sub K A1.y A0.y)), K.add A0.z (K.mul θ (sub K A1.z A0.z))⟩ : V3 R))
      (EnstDiff.sub3 K
        (⟨K.add B0.x (K.mul θ' (sub K B1.x B0.x)), K.add B0.y (K.mul θ' (sub K B1.y B0.y)), K.add B0.z (K.mul θ' (sub K B1.z B0.z))⟩ : V3 R)
        (⟨K.add A0.x (K.mul θ (sub K A1.x A0.x)), K.add A0.y (K.mul θ (sub K A1.y A0.y)), K.add A0.z (K.mul θ (sub K A1.z A0.z))⟩ : V3 R)))
      (K.mul (three K) (K.add (K.mul (K.mul e e) (dot3 K (EnstDiff.sub3 K A1 A0) (EnstDiff.sub3 K A1 A0)))
        (K.add (dot3 K (EnstDiff.sub3 K B0 A1) (EnstDiff.sub3 K B0 A1))
          (K.mul (K.mul θ' θ') (dot3 K (EnstDiff.sub3 K B1 B0) (EnstDiff.sub3 K B1 B0)))))) := by
  have hx := comp_bound K P A0.x A1.x B0.x B1.x θ e θ' hθe
  have hy := comp_bound K P A0.y A1.y B0.y B1.y θ e θ' hθe
  have hz := comp_bound K P A0.z A1.z B0.z B1.z θ e θ' hθe
  have s := le_add2' K P (le_add2' K P hx hy) hz
  rw [regroup] at s
  exact s

/-- e ≤ 1, 0 ≤ x ≤ G: e²x ≤ eG. -/
theorem scale_le (e x G : R) (he : P.nn e) (he1 : Le K P e K.one) (hx : P.nn x) (h : Le K P x G) :
    Le K P (K.mul (K.mul e e) x) (K.mul e G) := by
  have h1 : Le K P (K.mul e x) G := le_trans' K P _ _ _ (mul_le_self K P e x he1 hx) h
  have e1 : K.mul (K.mul e e) x = K.mul e (K.mul e x) := by lib_ring
  rw [e1]
  exact le_mul_l K P e he h1

/-- **Across steps, summed over modes.** -/
theorem modes_cross (l : List I) (a : Nat → I → V3 R) (k j : Nat) (θ e θ' e' G M : R)
    (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one)
    (hθ' : P.nn θ') (he' : P.nn e') (hθe' : K.add θ' e' = K.one)
    (hA : Le K P (nq K l (fun r => EnstDiff.sub3 K (a (k + 1) r) (a k r))) G)
    (hB : Le K P (nq K l (fun r => EnstDiff.sub3 K (a (k + 1 + j + 1) r) (a (k + 1 + j) r))) G)
    (hM : Le K P (nq K l (fun r => EnstDiff.sub3 K (a (k + 1 + j) r) (a (k + 1) r))) M) :
    Le K P (nq K l (fun r => EnstDiff.sub3 K (interp3 K a (k + 1 + j) θ' r) (interp3 K a k θ r)))
      (K.mul (three K) (K.add (K.mul e G) (K.add M (K.mul θ' G)))) := by
  have s := ForceBound.lsum_le K P _ _
    (fun r => mode_bound K P (a k r) (a (k + 1) r) (a (k + 1 + j) r) (a (k + 1 + j + 1) r) θ e θ' hθe) l
  rw [lsum_mul_left, lsum_add, lsum_mul_left, lsum_add, lsum_mul_left] at s
  have he1 : Le K P e K.one := ⟨θ, hθ, by rw [← hθe]; lib_ring⟩
  have hθ1 : Le K P θ' K.one := ⟨e', he', hθe'⟩
  have nA := ForceBound.lsum_nn K P (fun r => dot3 K (EnstDiff.sub3 K (a (k + 1) r) (a k r)) (EnstDiff.sub3 K (a (k + 1) r) (a k r)))
    (fun r => ForceBound.dot3_nn K P _) l
  have nC := ForceBound.lsum_nn K P (fun r => dot3 K (EnstDiff.sub3 K (a (k + 1 + j + 1) r) (a (k + 1 + j) r)) (EnstDiff.sub3 K (a (k + 1 + j + 1) r) (a (k + 1 + j) r)))
    (fun r => ForceBound.dot3_nn K P _) l
  have b1 := scale_le K P e _ G he he1 nA hA
  have b3 := scale_le K P θ' _ G hθ' hθ1 nC hB
  have b := le_mul_l K P (three K) (nn_three K P) (le_add2' K P b1 (le_add2' K P hM b3))
  exact le_trans' K P _ _ _ s b

/-- **Weighted form** (w = ν³ in GlobalHolder): bounds on w·N give the bound on w·N of the interpolant difference. -/
theorem modes_cross_w (l : List I) (a : Nat → I → V3 R) (k j : Nat) (w θ e θ' e' G M : R) (hw : P.nn w)
    (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one)
    (hθ' : P.nn θ') (he' : P.nn e') (hθe' : K.add θ' e' = K.one)
    (hA : Le K P (K.mul w (nq K l (fun r => EnstDiff.sub3 K (a (k + 1) r) (a k r)))) G)
    (hB : Le K P (K.mul w (nq K l (fun r => EnstDiff.sub3 K (a (k + 1 + j + 1) r) (a (k + 1 + j) r)))) G)
    (hM : Le K P (K.mul w (nq K l (fun r => EnstDiff.sub3 K (a (k + 1 + j) r) (a (k + 1) r)))) M) :
    Le K P (K.mul w (nq K l (fun r => EnstDiff.sub3 K (interp3 K a (k + 1 + j) θ' r) (interp3 K a k θ r))))
      (K.mul (three K) (K.add (K.mul e G) (K.add M (K.mul θ' G)))) := by
  have s := ForceBound.lsum_le K P _ _
    (fun r => mode_bound K P (a k r) (a (k + 1) r) (a (k + 1 + j) r) (a (k + 1 + j + 1) r) θ e θ' hθe) l
  rw [lsum_mul_left, lsum_add, lsum_mul_left, lsum_add, lsum_mul_left] at s
  have sw := le_mul_l K P w hw s
  have he1 : Le K P e K.one := ⟨θ, hθ, by rw [← hθe]; lib_ring⟩
  have hθ1 : Le K P θ' K.one := ⟨e', he', hθe'⟩
  have nA := P.nn_mul _ _ hw (ForceBound.lsum_nn K P (fun r => dot3 K (EnstDiff.sub3 K (a (k + 1) r) (a k r)) (EnstDiff.sub3 K (a (k + 1) r) (a k r)))
    (fun r => ForceBound.dot3_nn K P _) l)
  have nC := P.nn_mul _ _ hw (ForceBound.lsum_nn K P (fun r => dot3 K (EnstDiff.sub3 K (a (k + 1 + j + 1) r) (a (k + 1 + j) r)) (EnstDiff.sub3 K (a (k + 1 + j + 1) r) (a (k + 1 + j) r)))
    (fun r => ForceBound.dot3_nn K P _) l)
  have b1 := scale_le K P e _ G he he1 nA hA
  have b3 := scale_le K P θ' _ G hθ' hθ1 nC hB
  have b := le_mul_l K P (three K) (nn_three K P) (le_add2' K P b1 (le_add2' K P hM b3))
  have e1 : ∀ A B C : R, K.mul w (K.mul (three K) (K.add (K.mul (K.mul e e) A) (K.add B (K.mul (K.mul θ' θ') C))))
      = K.mul (three K) (K.add (K.mul (K.mul e e) (K.mul w A)) (K.add (K.mul w B) (K.mul (K.mul θ' θ') (K.mul w C)))) := by
    intro A B C; unfold three; lib_ring
  rw [e1] at sw
  exact le_trans' K P _ _ _ sw b

/-- **Hölder modulus of the interpolants from a grid bound** (the conclusion of GlobalHolder.global_holder,
    w = ν³): w·N(a(T + k) − a(T)) ≤ k·C for all T, k gives, for s = k + θ and s' = k + 1 + j + θ',
    w·N(u(s') − u(s)) ≤ 3(e·C + j·C + θ'·C) = 3(s' − s)·C. -/
theorem holder_interp (l : List I) (a : Nat → I → V3 R) (w C : R) (hw : P.nn w)
    (HG : ∀ T k, Le K P (K.mul w (nq K l (fun r => EnstDiff.sub3 K (a (T + k) r) (a T r)))) (K.mul (castN K k) C))
    (k j : Nat) (θ e θ' e' : R) (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one)
    (hθ' : P.nn θ') (he' : P.nn e') (hθe' : K.add θ' e' = K.one) :
    Le K P (K.mul w (nq K l (fun r => EnstDiff.sub3 K (interp3 K a (k + 1 + j) θ' r) (interp3 K a k θ r))))
      (K.mul (three K) (K.add (K.mul e (K.mul (castN K 1) C)) (K.add (K.mul (castN K j) C) (K.mul θ' (K.mul (castN K 1) C))))) :=
  modes_cross_w K P l a k j w θ e θ' e' (K.mul (castN K 1) C) (K.mul (castN K j) C) hw hθ he hθe hθ' he' hθe'
    (HG k 1) (HG (k + 1 + j) 1) (HG (k + 1) j)

end Gen
end InterpModes

#print axioms InterpModes.comp_bound
#print axioms InterpModes.regroup
#print axioms InterpModes.mode_bound
#print axioms InterpModes.scale_le
#print axioms InterpModes.modes_cross
#print axioms InterpModes.modes_cross_w
#print axioms InterpModes.holder_interp
