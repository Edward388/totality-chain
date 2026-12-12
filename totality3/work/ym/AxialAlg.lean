/-
  ym/AxialAlg — T45, cycle 68 (Lad3 step 9, any compact group): group/representation algebra and right invariance
  for the non-abelian axial gauge.

    gprod l              ordered product l_0 l_1 ⋯ of group elements
    zipMul c Xs          (c_0 X_0, c_1 X_1, …)
    rho_gprod            ρ(l_0 ⋯ l_{n−1}) = ρ(l_0)⋯ρ(l_{n−1})            (ρ a homomorphism on index sums)
    rho_interleave       ρ((c_0 X_0)(c_1 X_1)⋯) = msand c (X.map ρ)
    It_rinv              right invariance of μ ⇒ It_A(F ∘ zipMul · Xs) = It_A F

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Sandwich

namespace AxialAlg

open YMChain LinkIntegral Strip2D Sandwich

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]

def gprod : List G → G
  | [] => Gp.one
  | g :: l => Gp.mul g (gprod l)

def zipMul : List G → List G → List G
  | g :: c, x :: Xs => Gp.mul g x :: zipMul c Xs
  | [], _ => []
  | _ :: _, [] => []

variable (ρ : G → ι → ι → R) (idx : List ι)
  (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
  (hone : ∀ i j, ρ Gp.one i j = delta K i j)

theorem rho_gprod (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j) :
    ∀ (l : List G) (i j : ι), ρ (gprod Gp l) i j = mlist K idx (l.map ρ) i j
  | [], i, j => hone i j
  | g :: l, i, j => by
    show ρ (Gp.mul g (gprod Gp l)) i j = sumK K (fun k => K.mul (ρ g i k) (mlist K idx (l.map ρ) k j)) idx
    rw [hom]
    exact sumK_ext K _ _ (fun k => by rw [rho_gprod hom hone l k j]) idx

theorem rho_interleave (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j) :
    ∀ (c Xs : List G), c.length = Xs.length → ∀ i j,
      ρ (gprod Gp (zipMul Gp c Xs)) i j = msand K ρ idx c (Xs.map ρ) i j
  | [], [], _, i, j => hone i j
  | [], _ :: _, h, _, _ => absurd h Nat.noConfusion
  | _ :: _, [], h, _, _ => absurd h Nat.noConfusion
  | g :: c, x :: Xs, h, i, j => by
    show ρ (Gp.mul (Gp.mul g x) (gprod Gp (zipMul Gp c Xs))) i j
      = sumK K (fun k => K.mul (ρ g i k) (sumK K (fun l => K.mul (ρ x k l) (msand K ρ idx c (Xs.map ρ) l j)) idx)) idx
    rw [Gp.assoc, hom]
    refine sumK_ext K _ _ (fun k => ?_) idx
    rw [hom]
    congr 1
    exact sumK_ext K _ _ (fun l => by rw [rho_interleave hom hone c Xs (Nat.succ.inj h) l j]) idx

/-- **Right invariance of the iterated integral.** -/
theorem It_rinv (μ : (G → R) → R) (hμ : Lin K μ) (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f) :
    ∀ (Xs : List G) (F : List G → R), It μ Xs.length (fun c => F (zipMul Gp c Xs)) = It μ Xs.length F
  | [], F => by show F (zipMul Gp [] []) = F []; rfl
  | x :: Xs, F => by
    show μ (fun g => It μ Xs.length (fun c => F (zipMul Gp (g :: c) (x :: Xs)))) = μ (fun g => It μ Xs.length (fun c => F (g :: c)))
    have e : ∀ g, It μ Xs.length (fun c => F (zipMul Gp (g :: c) (x :: Xs))) = It μ Xs.length (fun c => F (Gp.mul g x :: c)) :=
      fun g => It_rinv μ hμ hr Xs (fun c => F (Gp.mul g x :: c))
    rw [hμ.ext _ _ e]
    exact hr (fun g => It μ Xs.length (fun c => F (g :: c))) x

end AxialAlg

#print axioms AxialAlg.rho_gprod
#print axioms AxialAlg.rho_interleave
#print axioms AxialAlg.It_rinv
