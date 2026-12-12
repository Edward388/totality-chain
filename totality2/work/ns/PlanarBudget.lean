/-
  ns/PlanarBudget.lean — T37 map step 2½D-H1 (piece -4f): the exact planar enstrophy budget. For a run of the
  projected Crank–Nicolson Fourier–Galerkin scheme on the planar class (PlanarGlobal hypotheses), with
  A_t = Σ_r w_r² |a_{t+1,r} + a_{t,r}|², w_r = |k_r|²:
    z_ident   Z(a_{t+1}) + hν·A_t = Z(a_t)                      (one step, exact: the force is neutral)
    z_budget  Z(a_T) + Σ_{t<T} hν·A_t = Z(a_0)                  (telescoped)
  so the dissipation sum Σ hν A_t is at most the initial enstrophy, uniformly in T and in the truncation.
  This is the planar budget that the rate G_t of ns/ZH1Bound is summed against.
    Adiss, sumN, z_ident, z_budget
  Lean 4 core plus ns/PlanarGlobal. Proofs by hand.
-/
import ns.PlanarGlobal

namespace PlanarBudget
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2 PlanarCN DyadicSmallGlobal PlanarInv PlanarGlobal

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

/-- The dissipation of one step: Σ w² |a' + a|². -/
def Adiss (k2 : I → V2 R) (l : List I) (a a' : I → V3 R) : R :=
  lsum K (fun r => K.mul (n2 K (k2 r)) (K.mul (n2 K (k2 r)) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l

def sumN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (f n) (sumN f n)

/-- **One exact step of the planar enstrophy budget.** -/
theorem z_ident (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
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
    (t : Nat) :
    K.add (Zs K k2 l (a (t + 1))) (K.mul (K.mul h ν) (Adiss K k2 l (a t) (a (t + 1)))) = Zs K k2 l (a t) := by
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
  have c := cn_sum K (fun r => n2 K (k2 r)) h ν (a t) (a (t + 1)) _ (st t) l
  have n := planar_neutral K k2 κ κ' δ ι (fun p => add3 K (a (t + 1) p) (a t p)) l hκ hz hdv hs1 hsw htri h6
  rw [show sv K (a t) (a (t + 1)) = (fun p => add3 K (a (t + 1) p) (a t p)) from rfl] at c
  rw [n] at c
  have e0 : K.add (lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (a t r) (a t r))) l) (K.mul h K.zero)
      = lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (a t r) (a t r))) l := by
    generalize lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (a t r) (a t r))) l = X
    lib_ring
  rw [e0] at c
  exact c

/-- **The planar enstrophy budget**: Z(a_T) + Σ_{t<T} hν A_t = Z(a_0). -/
theorem z_budget (h10 : K.one ≠ K.zero) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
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
    ∀ T, K.add (Zs K k2 l (a T)) (sumN K (fun t => K.mul (K.mul h ν) (Adiss K k2 l (a t) (a (t + 1)))) T)
      = Zs K k2 l (a 0)
  | 0 => by
    show K.add (Zs K k2 l (a 0)) K.zero = Zs K k2 l (a 0)
    exact add_zero' K _
  | T + 1 => by
    have ih := z_budget h10 k2 κ κ' δ ι h ν a l hl hh hν hκ hκ' h0z h0d hs1 hsw htri h2 h6 st T
    have one := z_ident K O h10 k2 κ κ' δ ι h ν a l hl hh hν hκ hκ' h0z h0d hs1 hsw htri h2 h6 st T
    show K.add (Zs K k2 l (a (T + 1))) (K.add (K.mul (K.mul h ν) (Adiss K k2 l (a T) (a (T + 1))))
      (sumN K (fun t => K.mul (K.mul h ν) (Adiss K k2 l (a t) (a (t + 1)))) T)) = Zs K k2 l (a 0)
    rw [← ih, ← one]
    generalize Zs K k2 l (a (T + 1)) = Z1
    generalize K.mul (K.mul h ν) (Adiss K k2 l (a T) (a (T + 1))) = D
    generalize sumN K (fun t => K.mul (K.mul h ν) (Adiss K k2 l (a t) (a (t + 1)))) T = S
    lib_ring

end Ord
end PlanarBudget

#print axioms PlanarBudget.z_ident
#print axioms PlanarBudget.z_budget
