/-
  ns/PlanarInv.lean — T37 goal s6g route (2), fourth piece: the projected Crank–Nicolson step of the 3D
  Fourier–Galerkin scheme keeps the planar class, without assuming uniqueness of the implicit step.
  Over an ordered ring without zero divisors (OrdR), with k_r = (k2_r, 0), w_r = |k2_r|², s = a' + a:
    one_add_ne     1 + y ≠ 0 for y ≥ 0
    div_step       (1 + hνw)(a' · k) = 0 from the step, a · k = 0 and F · k = 0  ⇒  a' · k = 0
    proj_z         the projection keeps the z-part when k_z = 0
    zsum_zero      a sum of nonnegative terms vanishing forces every term to vanish
    planar_step    a planar divergence-free a and any CN step a' give a' planar (z = 0 on the mode list) and
                   divergence-free — the z-part is a passive scalar: Σ (1 + hνw) z'² = h·B(k, s, Z, Z) = 0.

  Lean 4 core plus ns/PlanarCN, ns/DyadicSmallGlobal (OrdR, nn_sum_zero), lib/RingTac. Proofs by hand.
-/
import ns.PlanarCN
import ns.DyadicSmallGlobal

namespace PlanarInv
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2 PlanarCN DyadicSmallGlobal

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem one_nn : O.nn K.one := by
  have e := O.nn_sq K.one
  rw [K.one_mul] at e
  exact e

theorem one_add_ne (h10 : K.one ≠ K.zero) (y : R) (hy : O.nn y) : K.add K.one y ≠ K.zero :=
  fun e => h10 (nn_sum_zero K O _ _ (one_nn K O) hy e)

theorem div_step (h ν w : R) (k : V2 R) (a a' F : V3 R) (st : StepV K h ν w a' a F)
    (ha : K.add (K.mul a.x k.x) (K.mul a.y k.y) = K.zero) (hF : K.add (K.mul F.x k.x) (K.mul F.y k.y) = K.zero) :
    K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add (K.mul a'.x k.x) (K.mul a'.y k.y)) = K.zero := by
  have e : K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add (K.mul a'.x k.x) (K.mul a'.y k.y))
      = K.add (K.add (K.add
          (K.mul (K.add (K.add a'.x (K.neg a.x))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x)))) k.x)
          (K.mul (K.add (K.add a'.y (K.neg a.y))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y)))) k.y))
          (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add (K.mul a.x k.x) (K.mul a.y k.y))))
        (K.mul h (K.add (K.mul F.x k.x) (K.mul F.y k.y))) := by
    generalize a'.x = A
    generalize a'.y = B
    generalize a.x = x
    generalize a.y = y
    generalize F.x = fx
    generalize F.y = fy
    generalize k.x = kx
    generalize k.y = ky
    lib_ring
  rw [e, st.1, st.2.1, ha, hF]
  generalize K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x) = X
  generalize K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y) = Y
  generalize k.x = kx
  generalize k.y = ky
  lib_ring

theorem proj_z (κ : R) (k : V2 R) (N : V3 R) : (proj K κ (emb K k) N).z = N.z := by
  show K.add N.z (K.neg (K.mul (K.mul (dot3 K (emb K k) N) κ) K.zero)) = N.z
  generalize dot3 K (emb K k) N = d
  generalize N.z = z
  lib_ring

theorem proj_div (κ : R) (k : V2 R) (N : V3 R) (hκ : K.mul (dot3 K (emb K k) (emb K k)) κ = K.one) :
    K.add (K.mul (proj K κ (emb K k) N).x k.x) (K.mul (proj K κ (emb K k) N).y k.y) = K.zero := by
  have e := div_free K κ (emb K k) N hκ
  have t : dot3 K (emb K k) (proj K κ (emb K k) N)
      = K.add (K.add (K.mul (proj K κ (emb K k) N).x k.x) (K.mul (proj K κ (emb K k) N).y k.y))
          (K.mul K.zero (proj K κ (emb K k) N).z) := by
    show K.add (K.add (K.mul k.x (proj K κ (emb K k) N).x) (K.mul k.y (proj K κ (emb K k) N).y))
        (K.mul K.zero (proj K κ (emb K k) N).z) = _
    generalize (proj K κ (emb K k) N).x = px
    generalize (proj K κ (emb K k) N).y = py
    generalize (proj K κ (emb K k) N).z = pz
    generalize k.x = kx
    generalize k.y = ky
    lib_ring
  rw [t] at e
  have z0 : K.mul K.zero (proj K κ (emb K k) N).z = K.zero := zero_mul' K _
  rw [z0, add_zero'] at e
  exact e

theorem zsum_zero (f : I → R) (hf : ∀ i, O.nn (f i)) : ∀ l : List I, lsum K f l = K.zero → ∀ r, r ∈ l → f r = K.zero
  | [], _, _, hr => nomatch hr
  | p :: l, h, r, hr => by
    have hl : O.nn (lsum K f l) := lnn K O.toCone f hf l
    have h' : K.add (f p) (lsum K f l) = K.zero := h
    have fp : f p = K.zero := nn_sum_zero K O _ _ (hf p) hl h'
    have fl : lsum K f l = K.zero := nn_sum_zero K O _ _ hl (hf p) ((K.add_comm _ _).trans h')
    cases hr with
    | head => exact fp
    | tail _ hm => exact zsum_zero f hf l fl r hm

/-- The 3D triad relation for embedded wave vectors. -/
theorem tri3 (p q r : V2 R) (t : Triad K p q r) : add3 K (emb K q) (emb K r) = neg3 K (emb K p) := by
  apply v3_ext
  · show K.add q.x r.x = K.neg p.x
    rw [t.1]
    generalize q.x = a
    generalize r.x = b
    lib_ring
  · show K.add q.y r.y = K.neg p.y
    rw [t.2]
    generalize q.y = a
    generalize r.y = b
    lib_ring
  · show K.add K.zero K.zero = K.neg K.zero
    lib_ring

def sv (a a' : I → V3 R) (p : I) : V3 R := add3 K (a' p) (a p)
def zv (a' : I → V3 R) (q : I) : V3 R := ⟨K.zero, K.zero, (a' q).z⟩

/-- **The CN step keeps the planar class.** -/
theorem planar_step (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a a' : I → V3 R) (l : List I) (hh : O.nn h) (hν : O.nn ν)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2 r)) (emb K (k2 r))) (κ' r) = K.one)
    (haz : ∀ r, (a r).z = K.zero) (had : ∀ r, K.add (K.mul (a r).x (k2 r).x) (K.mul (a r).y (k2 r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ r, StepV K h ν (n2 K (k2 r)) (a' r) (a r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (sv K a a') r))) :
    (∀ r, K.add (K.mul (a' r).x (k2 r).x) (K.mul (a' r).y (k2 r).y) = K.zero) ∧
    (∀ r, r ∈ l → (a' r).z = K.zero) := by
  have hw : ∀ r, O.nn (n2 K (k2 r)) := fun r => O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)
  have hpos : ∀ r, K.add K.one (K.mul h (K.mul ν (n2 K (k2 r)))) ≠ K.zero := fun r =>
    one_add_ne K O h10 _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν (hw r)))
  have hd : ∀ r, K.add (K.mul (a' r).x (k2 r).x) (K.mul (a' r).y (k2 r).y) = K.zero := fun r =>
    match O.noZD _ _ (div_step K h ν _ (k2 r) (a r) (a' r) _ (st r) (had r) (proj_div K _ (k2 r) _ (hκ' r))) with
    | Or.inl e => absurd e (hpos r)
    | Or.inr e => e
  refine ⟨hd, ?_⟩
  have sdiv : ∀ p, dot3 K (sv K a a' p) (emb K (k2 p)) = K.zero := fun p => by
    have t : dot3 K (sv K a a' p) (emb K (k2 p))
        = K.add (K.add (K.add (K.mul (a' p).x (k2 p).x) (K.mul (a' p).y (k2 p).y))
            (K.add (K.mul (a p).x (k2 p).x) (K.mul (a p).y (k2 p).y))) (K.mul (K.add (a' p).z (a p).z) K.zero) := by
      show K.add (K.add (K.mul (K.add (a' p).x (a p).x) (k2 p).x) (K.mul (K.add (a' p).y (a p).y) (k2 p).y))
          (K.mul (K.add (a' p).z (a p).z) K.zero) = _
      generalize (a' p).x = A
      generalize (a' p).y = B
      generalize (a p).x = x
      generalize (a p).y = y
      generalize (k2 p).x = kx
      generalize (k2 p).y = ky
      generalize K.add (a' p).z (a p).z = c
      lib_ring
    rw [t, hd p, had p]
    generalize K.add (a' p).z (a p).z = c
    lib_ring
  have htri3 : ∀ p q r, δ p q r = K.zero ∨
      (δ p q r = K.one ∧ add3 K (emb K (k2 q)) (emb K (k2 r)) = neg3 K (emb K (k2 p))) := fun p q r =>
    match htri p q r with
    | Or.inl e => Or.inl e
    | Or.inr e => Or.inr ⟨e.1, tri3 K _ _ _ e.2⟩
  have hsym : ∀ p q r, δ p q r = δ p r q := fun p q r => ((hs1 q p r).trans (hsw p q r)).symm
  have neut := neutral K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') sdiv htri3 hsym h2
  have nlz : ∀ r, (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (sv K a a') r).z
      = (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).z := fun r => by
    show lsum K (fun p => lsum K (fun q =>
        K.mul (coef K δ ι (fun p => emb K (k2 p)) (sv K a a') p q r) (sv K a a' q).z) l) l
      = lsum K (fun p => lsum K (fun q =>
        K.mul (coef K δ ι (fun p => emb K (k2 p)) (sv K a a') p q r) (zv K a' q).z) l) l
    apply lsum_ext; intro p
    apply lsum_ext; intro q
    show K.mul (coef K δ ι (fun p => emb K (k2 p)) (sv K a a') p q r) (K.add (a' q).z (a q).z)
      = K.mul (coef K δ ι (fun p => emb K (k2 p)) (sv K a a') p q r) (a' q).z
    rw [haz q, add_zero']
  -- per mode: z'² + hνw z'² = h z' N_z
  have term : ∀ r, K.add (K.mul (a' r).z (a' r).z) (K.mul h (K.mul ν (K.mul (n2 K (k2 r)) (K.mul (a' r).z (a' r).z))))
      = K.mul h (dot3 K (zv K a' r) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r)) := fun r => by
    have ez := (st r).2.2
    rw [haz r, proj_z, nlz r] at ez
    have dz : dot3 K (zv K a' r) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r)
        = K.mul (a' r).z (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).z := by
      show K.add (K.add (K.mul K.zero (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).x)
          (K.mul K.zero (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).y))
          (K.mul (a' r).z (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).z) = _
      generalize (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).x = nx
      generalize (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).y = ny
      generalize (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).z = nz
      generalize (a' r).z = z
      lib_ring
    rw [dz]
    revert ez
    generalize (Nl K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') r).z = Nz
    generalize (a' r).z = z
    generalize n2 K (k2 r) = w
    intro ez
    have e : K.add (K.mul z z) (K.mul h (K.mul ν (K.mul w (K.mul z z))))
        = K.add (K.mul z (K.add (K.add z (K.neg K.zero))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add z K.zero)))) Nz))))) (K.mul h (K.mul z Nz)) := by
      lib_ring
    rw [e, ez]
    generalize K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add z K.zero)))) Nz) = X
    lib_ring
  have tsum : lsum K (fun r => K.add (K.mul (a' r).z (a' r).z)
      (K.mul h (K.mul ν (K.mul (n2 K (k2 r)) (K.mul (a' r).z (a' r).z))))) l = K.zero := by
    rw [lsum_ext K _ _ term l, lsum_mul_left,
      ← B_eq K l δ ι (fun p => emb K (k2 p)) (sv K a a') (zv K a') (zv K a'), neut, mul_zero K]
  intro r hr
  have t0 : K.add (K.mul (a' r).z (a' r).z) (K.mul h (K.mul ν (K.mul (n2 K (k2 r)) (K.mul (a' r).z (a' r).z))))
      = K.zero := zsum_zero K O _ (fun r => O.nn_add _ _ (O.nn_sq _)
    (O.nn_mul _ _ hh (O.nn_mul _ _ hν (O.nn_mul _ _ (hw r) (O.nn_sq _))))) l tsum r hr
  have f : K.add (K.mul (a' r).z (a' r).z) (K.mul h (K.mul ν (K.mul (n2 K (k2 r)) (K.mul (a' r).z (a' r).z))))
      = K.mul (K.add K.one (K.mul h (K.mul ν (n2 K (k2 r))))) (K.mul (a' r).z (a' r).z) := by
    generalize (a' r).z = z
    generalize n2 K (k2 r) = w
    lib_ring
  rw [f] at t0
  match O.noZD _ _ t0 with
  | Or.inl e => exact absurd e (hpos r)
  | Or.inr e =>
    match O.noZD _ _ e with
    | Or.inl e' => exact e'
    | Or.inr e' => exact e'

end Ord
end PlanarInv

#print axioms PlanarInv.one_nn
#print axioms PlanarInv.one_add_ne
#print axioms PlanarInv.div_step
#print axioms PlanarInv.proj_z
#print axioms PlanarInv.proj_div
#print axioms PlanarInv.zsum_zero
#print axioms PlanarInv.tri3
#print axioms PlanarInv.planar_step
