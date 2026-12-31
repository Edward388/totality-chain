/-
  ym/TimePts — T45, CL1-b3 (Band0, region of BandP, step 47m-10w): the time links as a part of the points.
  W(x, y) = Σ_h u(h) V(x, h, y) is a kernel with a sum inside each step.  On the pairs (x, g) with the weights w(x) u(g) put V'((x, g), (y, h)) = V(x, h, y).
    no_g     the powers of V' do not depend on the first g
    pow_p    **W^n(x, y) = Σ_h u(h) V'^n((x, g), (y, h)) for every g**
    tr_p     **the closed paths: Σ_x w(x) W^n(x, x) = Σ_(x,g) w(x) u(g) V'^n((x, g), (x, g))**
  With the gauge fixed at each time the average over the time links cannot be collected at the end (ym/GaugeProj); on the pairs there is no sum inside a step,
  so the exchange of the ends of two paths (ym/EndSwap) can shift the time links too.
  Finite sums over a commutative ring.  Lean 4 core only, no axioms.
-/
import ym.GaugeProj
import ym.PushProd
import ym.PowSym

namespace TimePts

open YMChain UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono OrbitCell
open PushProd (I_pr ww px)

section
variable {R : Type} (K : DetChain.CRing R) {A H : Type} (w : A → R) (l : List A) (u : H → R) (m : List H) (V : A → H → A → R)

/-- the kernel with the sum inside -/
def Wi (x y : A) : R := I K u m (fun h => V x h y)
/-- the kernel on the pairs -/
def Vp (p q : A × H) : R := V p.1 q.2 q.1

/-- **the first time link is not seen** -/
theorem no_g : ∀ n x g g' q, pow K (ww K w u) (Vp V) (px m l) n (x, g) q = pow K (ww K w u) (Vp V) (px m l) n (x, g') q
  | 0, _, _, _, _ => rfl
  | n + 1, x, g, g', q => by
    rw [PowSym.pow_s, PowSym.pow_s]
    exact I_cg K _ _ _ _ (fun _ => rfl)

/-- **the powers** -/
theorem pow_p : ∀ n x g y, pow K w (Wi K u m V) l n x y = I K u m (fun h => pow K (ww K w u) (Vp V) (px m l) n (x, g) (y, h))
  | 0, _, _, _ => rfl
  | n + 1, x, g, y => by
    rw [PowSym.pow_s]
    have e : ∀ h, pow K (ww K w u) (Vp V) (px m l) (n + 1) (x, g) (y, h) =
        I K w l (fun z => I K u m (fun h' => K.mul (V x h' z) (pow K (ww K w u) (Vp V) (px m l) n (z, g) (y, h)))) := fun h => by
      rw [PowSym.pow_s]
      refine (I_pr K w l u m _).trans (I_cg K w l _ _ (fun z => I_cg K u m _ _ (fun h' => ?_)))
      show K.mul (V x h' z) (pow K (ww K w u) (Vp V) (px m l) n (z, h') (y, h)) = _
      rw [no_g K w l u m V n z h' g]
    refine Eq.trans ?_ (I_cg K u m _ _ e).symm
    rw [sw2 K w l u m (fun h z => I K u m (fun h' => K.mul (V x h' z) (pow K (ww K w u) (Vp V) (px m l) n (z, g) (y, h))))]
    refine I_cg K w l _ _ (fun z => ?_)
    rw [pow_p n z g y]
    unfold Wi
    rw [I_mu]
    exact I_sw K u m (fun h' h => K.mul (V x h' z) (pow K (ww K w u) (Vp V) (px m l) n (z, g) (y, h)))

/-- **the closed paths** -/
theorem tr_p (g : H) (n : Nat) : I K w l (fun x => pow K w (Wi K u m V) l n x x) = I K (ww K w u) (px m l) (fun p => pow K (ww K w u) (Vp V) (px m l) n p p) := by
  refine Eq.trans (I_cg K w l _ _ (fun x => ?_)) (I_pr K w l u m (fun p => pow K (ww K w u) (Vp V) (px m l) n p p)).symm
  exact (pow_p K w l u m V n x g x).trans (I_cg K u m _ _ (fun h => no_g K w l u m V n x g h (x, h)))
end

end TimePts
#print axioms TimePts.no_g
#print axioms TimePts.pow_p
#print axioms TimePts.tr_p
