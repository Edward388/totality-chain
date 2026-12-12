/-
  ns/Global25.lean — T37 goal s6g route (2): the global bound of the 2½D class for the projected Crank–Nicolson
  Fourier–Galerkin scheme of 3D Navier–Stokes (k_z = 0), for every horizontally divergence-free datum and every t:
      Z(hz a_t) ≤ Z(hz a_0)   and   Σ θ_t² ≤ Σ θ_0²   (θ = a_z),
  with no smallness and constants independent of the truncation.
    div_all       every a_t is horizontally divergence-free (PlanarGlobal.planar_all on the horizontal run)
    theta_step    Σ θ_{t+1}² ≤ Σ θ_t² (PassiveZ)
    global25      the statement

  Lean 4 core plus ns/Decouple25, ns/PassiveZ. Proofs by hand.
-/
import ns.Decouple25
import ns.PassiveZ

namespace Global25
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D GalerkinForce Planar3D LerayProj LerayProj2
  PlanarCN DyadicSmallGlobal PlanarInv PlanarGlobal Decouple25 PassiveZ

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

def Eth (l : List I) (b : I → V3 R) : R := lsum K (fun r => K.mul (b r).z (b r).z) l

theorem global25 (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a : Nat → I → V3 R) (l : List I) (hl : ∀ r, r ∈ l) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2 r)) (emb K (k2 r))) (κ' r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2 r).x) (K.mul (a 0 r).y (k2 r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (n2 K (k2 r)) (a (t + 1) r) (a t r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (a t) (a (t + 1))) (sv K (a t) (a (t + 1))) r))) :
    ∀ t, Le K O.toCone (Zs K k2 l (fun r => hz K (a t r))) (Zs K k2 l (fun r => hz K (a 0 r))) ∧
      Le K O.toCone (Eth K l (a t)) (Eth K l (a 0)) := by
  -- the horizontal run is planar: every a_t is horizontally divergence-free
  have hstep : ∀ t r, StepV K h ν (n2 K (k2 r)) (hz K (a (t + 1) r)) (hz K (a t r))
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p))
        (sv K (fun p => hz K (a t p)) (fun p => hz K (a (t + 1) p))) (sv K (fun p => hz K (a t p)) (fun p => hz K (a (t + 1) p))) r)) :=
    fun t r => step_hz K l δ ι h ν (n2 K (k2 r)) (κ' r) k2 (a t) (a (t + 1)) r (st t r)
  have pa := planar_all K O h10 k2 κ' δ ι h ν (fun t r => hz K (a t r)) l hl hh hν hκ' (fun _ => rfl) h0d
    hs1 hsw htri h2 hstep
  have htri3 : ∀ p q r, δ p q r = K.zero ∨
      (δ p q r = K.one ∧ add3 K (emb K (k2 q)) (emb K (k2 r)) = neg3 K (emb K (k2 p))) := fun p q r =>
    match htri p q r with
    | Or.inl e => Or.inl e
    | Or.inr e => Or.inr ⟨e.1, tri3 K _ _ _ e.2⟩
  have hsym : ∀ p q r, δ p q r = δ p r q := fun p q r => ((hs1 q p r).trans (hsw p q r)).symm
  have thstep : ∀ t, Le K O.toCone (Eth K l (a (t + 1))) (Eth K l (a t)) := fun t => by
    have sdiv : ∀ p, dot3 K (add3 K (a (t + 1) p) (a t p)) (emb K (k2 p)) = K.zero := fun p => by
      have e : dot3 K (add3 K (a (t + 1) p) (a t p)) (emb K (k2 p))
          = K.add (K.add (K.add (K.mul (a (t + 1) p).x (k2 p).x) (K.mul (a (t + 1) p).y (k2 p).y))
              (K.add (K.mul (a t p).x (k2 p).x) (K.mul (a t p).y (k2 p).y)))
              (K.mul (K.add (a (t + 1) p).z (a t p).z) K.zero) := by
        show K.add (K.add (K.mul (K.add (a (t + 1) p).x (a t p).x) (k2 p).x) (K.mul (K.add (a (t + 1) p).y (a t p).y) (k2 p).y))
          (K.mul (K.add (a (t + 1) p).z (a t p).z) K.zero) = _
        generalize (a (t + 1) p).x = A
        generalize (a (t + 1) p).y = B
        generalize (a t p).x = x
        generalize (a t p).y = y
        generalize (k2 p).x = kx
        generalize (k2 p).y = ky
        generalize K.add (a (t + 1) p).z (a t p).z = c
        lib_ring
      have d1 : K.add (K.mul (a (t + 1) p).x (k2 p).x) (K.mul (a (t + 1) p).y (k2 p).y) = K.zero := (pa (t + 1)).2 p
      have d0 : K.add (K.mul (a t p).x (k2 p).x) (K.mul (a t p).y (k2 p).y) = K.zero := (pa t).2 p
      rw [e, d1, d0]
      generalize K.add (a (t + 1) p).z (a t p).z = c
      lib_ring
    exact ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hh hν) (lnn K O.toCone _ (fun _ => O.nn_mul _ _
        (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _)) l),
      passive_z K l k2 κ' (fun r => n2 K (k2 r)) δ ι h ν (a t) (a (t + 1)) sdiv htri3 hsym h2 (st t)⟩
  have th : ∀ t, Le K O.toCone (Eth K l (a t)) (Eth K l (a 0)) := fun t => by
    induction t with
    | zero => exact le_refl' K O.toCone _
    | succ n ih => exact le_trans' K O.toCone _ _ _ (thstep n) ih
  intro t
  exact ⟨horiz_global K O h10 k2 κ κ' δ ι h ν a l hl hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st t, th t⟩

end Ord
end Global25

#print axioms Global25.global25
