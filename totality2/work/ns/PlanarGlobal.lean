/-
  ns/PlanarGlobal.lean — T37 goal s6g route (2), fifth piece: global enstrophy bound for the projected
  Crank–Nicolson Fourier–Galerkin scheme of 3D Navier–Stokes on the planar class, for every datum.
  Over an ordered ring without zero divisors, with a complete mode list l (every index occurs), wave vectors
  k_r = (k2_r, 0), and a run a_t of the scheme from a planar divergence-free a_0:
    planar_all     every a_t is planar and divergence-free
    z_step         Z(a_{t+1}) ≤ Z(a_t)
    planar_global  Z(a_t) ≤ Z(a_0) for all t (no smallness; constants independent of the truncation)

  Lean 4 core plus ns/PlanarInv, ns/PlanarCN. Proofs by hand.
-/
import ns.PlanarInv

namespace PlanarGlobal
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2 PlanarCN DyadicSmallGlobal PlanarInv

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

def Zs (k2 : I → V2 R) (l : List I) (b : I → V3 R) : R := lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (b r) (b r))) l

theorem planar_all (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a : Nat → I → V3 R) (l : List I) (hl : ∀ r, r ∈ l) (hh : O.nn h) (hν : O.nn ν)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2 r)) (emb K (k2 r))) (κ' r) = K.one)
    (h0z : ∀ r, (a 0 r).z = K.zero) (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2 r).x) (K.mul (a 0 r).y (k2 r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (n2 K (k2 r)) (a (t + 1) r) (a t r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (a t) (a (t + 1))) (sv K (a t) (a (t + 1))) r))) :
    ∀ t, (∀ r, (a t r).z = K.zero) ∧ (∀ r, K.add (K.mul (a t r).x (k2 r).x) (K.mul (a t r).y (k2 r).y) = K.zero)
  | 0 => ⟨h0z, h0d⟩
  | t + 1 =>
    have ih := planar_all h10 k2 κ' δ ι h ν a l hl hh hν hκ' h0z h0d hs1 hsw htri h2 st t
    have ps := planar_step K O h10 k2 κ' δ ι h ν (a t) (a (t + 1)) l hh hν hκ' ih.1 ih.2 hs1 hsw htri h2 (st t)
    ⟨fun r => ps.2 r (hl r), ps.1⟩

theorem z_step (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a : Nat → I → V3 R) (l : List I) (hl : ∀ r, r ∈ l) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2 r)) (emb K (k2 r))) (κ' r) = K.one)
    (h0z : ∀ r, (a 0 r).z = K.zero) (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2 r).x) (K.mul (a 0 r).y (k2 r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (n2 K (k2 r)) (a (t + 1) r) (a t r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (a t) (a (t + 1))) (sv K (a t) (a (t + 1))) r)))
    (t : Nat) : Le K O.toCone (Zs K k2 l (a (t + 1))) (Zs K k2 l (a t)) := by
  have p0 := planar_all K O h10 k2 κ' δ ι h ν a l hl hh hν hκ' h0z h0d hs1 hsw htri h2 st t
  have p1 := planar_all K O h10 k2 κ' δ ι h ν a l hl hh hν hκ' h0z h0d hs1 hsw htri h2 st (t + 1)
  have hz : ∀ p, (add3 K (a (t + 1) p) (a t p)).z = K.zero := fun p => by
    show K.add (a (t + 1) p).z (a t p).z = K.zero
    rw [p1.1 p, p0.1 p, add_zero']
  have hdv : ∀ p, K.add (K.mul (add3 K (a (t + 1) p) (a t p)).x (k2 p).x)
      (K.mul (add3 K (a (t + 1) p) (a t p)).y (k2 p).y) = K.zero := fun p => by
    have e : K.add (K.mul (add3 K (a (t + 1) p) (a t p)).x (k2 p).x) (K.mul (add3 K (a (t + 1) p) (a t p)).y (k2 p).y)
        = K.add (K.add (K.mul (a (t + 1) p).x (k2 p).x) (K.mul (a (t + 1) p).y (k2 p).y))
            (K.add (K.mul (a t p).x (k2 p).x) (K.mul (a t p).y (k2 p).y)) := by
      show K.add (K.mul (K.add (a (t + 1) p).x (a t p).x) (k2 p).x) (K.mul (K.add (a (t + 1) p).y (a t p).y) (k2 p).y) = _
      generalize (a (t + 1) p).x = A
      generalize (a (t + 1) p).y = B
      generalize (a t p).x = x
      generalize (a t p).y = y
      generalize (k2 p).x = kx
      generalize (k2 p).y = ky
      lib_ring
    rw [e, p1.2 p, p0.2 p, add_zero']
  exact planar_cn K O.toCone k2 κ κ' δ ι h ν (a t) (a (t + 1)) l hh hν hκ hz hdv hs1 hsw htri h6 (st t)

/-- **Global planar enstrophy bound.** -/
theorem planar_global (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a : Nat → I → V3 R) (l : List I) (hl : ∀ r, r ∈ l) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2 r)) (emb K (k2 r))) (κ' r) = K.one)
    (h0z : ∀ r, (a 0 r).z = K.zero) (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2 r).x) (K.mul (a 0 r).y (k2 r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (n2 K (k2 r)) (a (t + 1) r) (a t r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (sv K (a t) (a (t + 1))) (sv K (a t) (a (t + 1))) r))) :
    ∀ t, Le K O.toCone (Zs K k2 l (a t)) (Zs K k2 l (a 0))
  | 0 => le_refl' K O.toCone _
  | t + 1 =>
    le_trans' K O.toCone _ _ _
      (z_step K O h10 k2 κ κ' δ ι h ν a l hl hh hν hκ hκ' h0z h0d hs1 hsw htri h2 h6 st t)
      (planar_global h10 k2 κ κ' δ ι h ν a l hl hh hν hκ hκ' h0z h0d hs1 hsw htri h2 h6 st t)

end Ord
end PlanarGlobal

#print axioms PlanarGlobal.planar_all
#print axioms PlanarGlobal.z_step
#print axioms PlanarGlobal.planar_global
