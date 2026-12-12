/-
  ns/Decouple25.lean — T37 goal s6g route (2), 2½D: with wave vectors k_r = (k2_r, 0) the horizontal part of the
  projected Crank–Nicolson Fourier–Galerkin scheme does not see the z-part, so the horizontal part of any run is a
  planar run, and PlanarGlobal bounds the horizontal enstrophy for all t, for every datum (the z-part is a passive
  scalar, PassiveZ).
    hz            v ↦ (v_x, v_y, 0)
    coef_eq       the triad coefficient only reads the horizontal part (k_z = 0)
    nl_x, nl_y    the horizontal force only reads the horizontal part
    proj_x/y      the projection's horizontal part only reads the horizontal part of the force
    step_hz       a CN step of a gives a CN step of hz a
    horiz_global  Z(hz a_t) ≤ Z(hz a_0) for all t

  Lean 4 core plus ns/PlanarGlobal, lib/RingTac. Proofs by hand.
-/
import ns.PlanarGlobal

namespace Decouple25
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D GalerkinForce Planar3D LerayProj LerayProj2
  PlanarCN DyadicSmallGlobal PlanarInv PlanarGlobal

section Ring
variable {R : Type} (K : CRing R) {I : Type}

def hz (v : V3 R) : V3 R := ⟨v.x, v.y, K.zero⟩

theorem coef_eq (δ : I → I → I → R) (ι : R) (k2 : I → V2 R) (s s' : I → V3 R)
    (hx : ∀ q, (s' q).x = (s q).x) (hy : ∀ q, (s' q).y = (s q).y) (p q r : I) :
    coef K δ ι (fun p => emb K (k2 p)) s p q r = coef K δ ι (fun p => emb K (k2 p)) s' p q r := by
  show K.mul (δ p q r) (K.mul ι (K.add (K.add (K.mul (s p).x (k2 q).x) (K.mul (s p).y (k2 q).y)) (K.mul (s p).z K.zero)))
    = K.mul (δ p q r) (K.mul ι (K.add (K.add (K.mul (s' p).x (k2 q).x) (K.mul (s' p).y (k2 q).y)) (K.mul (s' p).z K.zero)))
  rw [hx p, hy p]
  generalize (s p).z = a
  generalize (s' p).z = b
  generalize K.add (K.mul (s p).x (k2 q).x) (K.mul (s p).y (k2 q).y) = c
  generalize δ p q r = d
  lib_ring

theorem nl_x (l : List I) (δ : I → I → I → R) (ι : R) (k2 : I → V2 R) (s s' : I → V3 R)
    (hx : ∀ q, (s' q).x = (s q).x) (hy : ∀ q, (s' q).y = (s q).y) (r : I) :
    (Nl K l δ ι (fun p => emb K (k2 p)) s s r).x = (Nl K l δ ι (fun p => emb K (k2 p)) s' s' r).x := by
  show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι (fun p => emb K (k2 p)) s p q r) (s q).x) l) l
    = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι (fun p => emb K (k2 p)) s' p q r) (s' q).x) l) l
  apply lsum_ext; intro p
  apply lsum_ext; intro q
  rw [coef_eq K δ ι k2 s s' hx hy p q r, hx q]

theorem nl_y (l : List I) (δ : I → I → I → R) (ι : R) (k2 : I → V2 R) (s s' : I → V3 R)
    (hx : ∀ q, (s' q).x = (s q).x) (hy : ∀ q, (s' q).y = (s q).y) (r : I) :
    (Nl K l δ ι (fun p => emb K (k2 p)) s s r).y = (Nl K l δ ι (fun p => emb K (k2 p)) s' s' r).y := by
  show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι (fun p => emb K (k2 p)) s p q r) (s q).y) l) l
    = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι (fun p => emb K (k2 p)) s' p q r) (s' q).y) l) l
  apply lsum_ext; intro p
  apply lsum_ext; intro q
  rw [coef_eq K δ ι k2 s s' hx hy p q r, hy q]

theorem proj_xy (κ : R) (k : V2 R) (N N' : V3 R) (hx : N'.x = N.x) (hy : N'.y = N.y) :
    (proj K κ (emb K k) N').x = (proj K κ (emb K k) N).x ∧ (proj K κ (emb K k) N').y = (proj K κ (emb K k) N).y := by
  have hd : dot3 K (emb K k) N' = K.add (K.add (K.mul k.x N.x) (K.mul k.y N.y)) (K.mul K.zero N'.z) := by
    show K.add (K.add (K.mul k.x N'.x) (K.mul k.y N'.y)) (K.mul K.zero N'.z) = _
    rw [hx, hy]
  have hd0 : dot3 K (emb K k) N = K.add (K.add (K.mul k.x N.x) (K.mul k.y N.y)) (K.mul K.zero N.z) := rfl
  have z1 : K.mul K.zero N'.z = K.zero := zero_mul' K _
  have z0 : K.mul K.zero N.z = K.zero := zero_mul' K _
  rw [z1] at hd
  rw [z0] at hd0
  constructor
  · show K.add N'.x (K.neg (K.mul (K.mul (dot3 K (emb K k) N') κ) k.x))
      = K.add N.x (K.neg (K.mul (K.mul (dot3 K (emb K k) N) κ) k.x))
    rw [hd, hd0, hx]
  · show K.add N'.y (K.neg (K.mul (K.mul (dot3 K (emb K k) N') κ) k.y))
      = K.add N.y (K.neg (K.mul (K.mul (dot3 K (emb K k) N) κ) k.y))
    rw [hd, hd0, hy]

theorem step_hz (l : List I) (δ : I → I → I → R) (ι h ν w κ' : R) (k2 : I → V2 R) (a a' : I → V3 R) (r : I)
    (st : StepV K h ν w (a' r) (a r)
      (proj K κ' (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (sv K a a') r))) :
    StepV K h ν w (hz K (a' r)) (hz K (a r))
      (proj K κ' (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (fun p => hz K (a p)) (fun p => hz K (a' p)))
        (sv K (fun p => hz K (a p)) (fun p => hz K (a' p))) r)) := by
  have hx : ∀ q, (sv K (fun p => hz K (a p)) (fun p => hz K (a' p)) q).x = (sv K a a' q).x := fun _ => rfl
  have hy : ∀ q, (sv K (fun p => hz K (a p)) (fun p => hz K (a' p)) q).y = (sv K a a' q).y := fun _ => rfl
  have pj := proj_xy K κ' (k2 r) _ _ (nl_x K l δ ι k2 _ _ hx hy r).symm (nl_y K l δ ι k2 _ _ hx hy r).symm
  have fz : (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (fun p => hz K (a p)) (fun p => hz K (a' p)))
      (sv K (fun p => hz K (a p)) (fun p => hz K (a' p))) r).z = K.zero :=
    force_z K l δ ι _ _ _ (fun _ => K.zero_add K.zero) r
  refine ⟨?_, ?_, ?_⟩
  · show K.add (a' r).x (K.neg (a r).x) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add (a' r).x (a r).x)))) _)
    rw [pj.1]; exact st.1
  · show K.add (a' r).y (K.neg (a r).y) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add (a' r).y (a r).y)))) _)
    rw [pj.2]; exact st.2.1
  · show K.add K.zero (K.neg K.zero) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add K.zero K.zero)))) _)
    rw [proj_z, fz]
    lib_ring

variable (O : OrdR K)

/-- **2½D horizontal enstrophy bound**: for any run of the 3D projected CN scheme with k_z = 0 and a
horizontally divergence-free datum, the horizontal enstrophy never exceeds its initial value. -/
theorem horiz_global (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a : Nat → I → V3 R) (l : List I) (hl : ∀ r, r ∈ l) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2 r)) (emb K (k2 r))) (κ' r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2 r).x) (K.mul (a 0 r).y (k2 r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (n2 K (k2 r)) (a (t + 1) r) (a t r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (a t) (a (t + 1))) (sv K (a t) (a (t + 1))) r)))
    (t : Nat) :
    Le K O.toCone (Zs K k2 l (fun r => hz K (a t r))) (Zs K k2 l (fun r => hz K (a 0 r))) :=
  planar_global K O h10 k2 κ κ' δ ι h ν (fun t r => hz K (a t r)) l hl hh hν hκ hκ' (fun _ => rfl) h0d
    hs1 hsw htri h2 h6
    (fun t r => step_hz K l δ ι h ν (n2 K (k2 r)) (κ' r) k2 (a t) (a (t + 1)) r (st t r)) t

end Ring
end Decouple25

#print axioms Decouple25.coef_eq
#print axioms Decouple25.nl_x
#print axioms Decouple25.nl_y
#print axioms Decouple25.proj_xy
#print axioms Decouple25.step_hz
#print axioms Decouple25.horiz_global
