/-
  ym/FibSwap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16x): the loss over a set of points from ONE mean value, by exchanging the ends
  of two closed paths; the end points are averaged too.
  h(y,y') = Σ_ω P(y,y',ω) is a symmetric kernel written as a sum over what lies between, t = Σ_y h(y,y).  t² is a sum over two closed paths y → y, y' → y', and
  Σ Σ h² a sum over the two paths y → y', y' → y.
    SwMean κ d ε   **the statement (OPEN for the slice)**: a map of the second sum into the first with weights J ≥ κ (1 + r) times the weight of the two closed paths,
                   the mean of r over the closed paths at least −d, and the defect of the map at most κ ε t²
    loss           **SwMean gives κ (1 − (d + ε)) t² ≤ Σ Σ h²**
  For exact exponentials κ is E(−c) and 1 + r = 1 + c − (the change of the action), so only the MEAN of the change of the action is asked for.
    cross, mode    for one Gaussian mode with the step A (x² + y²) − 2 C x y: the difference g of the two paths, g_0 = g_n = ρ, is moved to g + 2 f, f the classical
                   path with f_0 = 0 and f_n = −ρ; **the action changes by exactly −4 C ρ f_1**
    cheb           with U_0 = 0, U_1 = 1, C U_(t+2) + C U_t = 2 A U_(t+1) and v U_n = 1 the path is f_t = −ρ v U_t, and the change is 4 C ρ² v
  U_n grows like an exponential of the frequency times n, so the means of the modes are summable (by hand, not proved here).  Compare ym/TwRule, ym/TwBare and
  ym/BoxOne, where the exchange is asked at every pair of end points; and ym/GoodAve, which asks for the mean of a ratio.
  SwMean for the slice with constants uniform in the box is not proved here; Band0 and T45 stay open.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FibLoss
import ym.CubeMono

namespace FibSwap

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop GroupMv PairCube CubeMono SliceGp PushProd

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {Y X : Type} (w : Y → R) (ly : List Y) (u : X → R) (lx : List X) (w0 : ∀ y, O.le K.zero (w y)) (u0 : ∀ x, O.le K.zero (u x)) (P : Y → Y → X → R)

/-- the sum over two points and what lies between -/
def J4 (f : Y → X → Y → X → R) : R := I K w ly (fun y => I K u lx (fun x => I K w ly (fun y' => I K u lx (fun x' => f y x y' x'))))

/-- the kernel -/
def hh (y y' : Y) : R := I K u lx (P y y')

include w0 u0 in
theorem j_mo (f g : Y → X → Y → X → R) (h : ∀ y x y' x', O.le (f y x y' x') (g y x y' x')) : O.le (J4 K w ly u lx f) (J4 K w ly u lx g) :=
  I_mo K O w ly w0 _ _ (fun y => I_mo K O u lx u0 _ _ (fun x => I_mo K O w ly w0 _ _ (fun y' => I_mo K O u lx u0 _ _ (h y x y'))))

theorem j_ad (f g : Y → X → Y → X → R) : J4 K w ly u lx (fun y x y' x' => K.add (f y x y' x') (g y x y' x')) = K.add (J4 K w ly u lx f) (J4 K w ly u lx g) := by
  unfold J4
  rw [← I_ad]
  refine I_cg K w ly _ _ (fun y => ?_)
  rw [← I_ad]
  refine I_cg K u lx _ _ (fun x => ?_)
  rw [← I_ad]
  refine I_cg K w ly _ _ (fun y' => ?_)
  exact I_ad K u lx _ _

theorem j_c (c : R) (f : Y → X → Y → X → R) : J4 K w ly u lx (fun y x y' x' => K.mul c (f y x y' x')) = K.mul c (J4 K w ly u lx f) := by
  unfold J4
  rw [← I_c]
  refine I_cg K w ly _ _ (fun y => ?_)
  rw [← I_c]
  refine I_cg K u lx _ _ (fun x => ?_)
  rw [← I_c]
  refine I_cg K w ly _ _ (fun y' => ?_)
  exact I_c K u lx c _

theorem prd (f g : X → R) : I K u lx (fun x => I K u lx (fun x' => K.mul (f x) (g x'))) = K.mul (I K u lx f) (I K u lx g) := by
  have a : ∀ x, I K u lx (fun x' => K.mul (f x) (g x')) = K.mul (I K u lx g) (f x) := fun x => (I_c K u lx (f x) g).trans (K.mul_comm _ _)
  rw [I_cg K u lx _ _ a, I_c]
  exact K.mul_comm _ _

/-- the square of the trace -/
theorem tr2 : J4 K w ly u lx (fun y x y' x' => K.mul (P y y x) (P y' y' x')) = K.mul (I K w ly (fun y => hh K u lx P y y)) (I K w ly (fun y => hh K u lx P y y)) := by
  unfold J4
  have a : ∀ y, I K u lx (fun x => I K w ly (fun y' => I K u lx (fun x' => K.mul (P y y x) (P y' y' x')))) = K.mul (I K w ly (fun y => hh K u lx P y y)) (hh K u lx P y y) := fun y => by
    refine Eq.trans (I_cg K u lx _ (fun x => K.mul (I K w ly (fun y => hh K u lx P y y)) (P y y x)) (fun x => ?_)) (I_c K u lx _ _)
    refine Eq.trans (I_cg K w ly _ (fun y' => K.mul (P y y x) (hh K u lx P y' y')) (fun y' => I_c K u lx (P y y x) _)) ((I_c K w ly _ _).trans (K.mul_comm _ _))
  rw [I_cg K w ly _ _ a]
  exact I_c K w ly _ _

/-- the sum of the squares -/
theorem sq2 (sh : ∀ y y', hh K u lx P y y' = hh K u lx P y' y) :
    J4 K w ly u lx (fun y x y' x' => K.mul (P y y' x) (P y' y x')) = I K w ly (fun y => I K w ly (fun y' => K.mul (hh K u lx P y y') (hh K u lx P y y'))) := by
  unfold J4
  refine I_cg K w ly _ _ (fun y => ?_)
  rw [FibLoss.sw K u w ly (fun x y' => I K u lx (fun x' => K.mul (P y y' x) (P y' y x'))) lx]
  refine I_cg K w ly _ _ (fun y' => ?_)
  rw [prd K u lx (P y y') (P y' y)]
  exact congrArg (K.mul (hh K u lx P y y')) (sh y' y)

/-- **the exchange of the ends in the mean (open for the slice)** -/
def SwMean (κ d ε : R) : Prop :=
  ∃ (J r : Y → X → Y → X → R) (η : R),
    (∀ y x y' x', O.le (K.mul κ (K.mul (K.mul (P y y x) (P y' y' x')) (K.add K.one (r y x y' x')))) (J y x y' x')) ∧
    O.le (J4 K w ly u lx J) (K.add (J4 K w ly u lx (fun y x y' x' => K.mul (P y y' x) (P y' y x'))) η) ∧
    O.le (K.mul (K.neg d) (J4 K w ly u lx (fun y x y' x' => K.mul (P y y x) (P y' y' x')))) (J4 K w ly u lx (fun y x y' x' => K.mul (K.mul (P y y x) (P y' y' x')) (r y x y' x'))) ∧
    O.le η (K.mul (K.mul κ ε) (J4 K w ly u lx (fun y x y' x' => K.mul (P y y x) (P y' y' x'))))

include w0 u0 in
/-- **the loss from the mean of the exchange** -/
theorem loss (sh : ∀ y y', hh K u lx P y y' = hh K u lx P y' y) (κ d ε : R) (k0 : O.le K.zero κ) (H : SwMean K O w ly u lx P κ d ε) :
    O.le (K.mul (K.mul κ (K.add K.one (K.neg (K.add d ε)))) (K.mul (I K w ly (fun y => hh K u lx P y y)) (I K w ly (fun y => hh K u lx P y y))))
      (I K w ly (fun y => I K w ly (fun y' => K.mul (hh K u lx P y y') (hh K u lx P y y')))) := by
  obtain ⟨J, r, η, pt, a, mn, he⟩ := H
  have p := j_mo K O w ly u lx w0 u0 _ _ pt
  have e : J4 K w ly u lx (fun y x y' x' => K.mul κ (K.mul (K.mul (P y y x) (P y' y' x')) (K.add K.one (r y x y' x')))) =
      K.mul κ (K.add (J4 K w ly u lx (fun y x y' x' => K.mul (P y y x) (P y' y' x'))) (J4 K w ly u lx (fun y x y' x' => K.mul (K.mul (P y y x) (P y' y' x')) (r y x y' x')))) := by
    rw [← j_ad, ← j_c]
    unfold J4
    refine I_cg K w ly _ _ (fun y => I_cg K u lx _ _ (fun x => I_cg K w ly _ _ (fun y' => I_cg K u lx _ _ (fun x' => ?_))))
    show K.mul κ (K.mul (K.mul (P y y x) (P y' y' x')) (K.add K.one (r y x y' x'))) = K.mul κ (K.add (K.mul (P y y x) (P y' y' x')) (K.mul (K.mul (P y y x) (P y' y' x')) (r y x y' x')))
    generalize K.mul (P y y x) (P y' y' x') = b
    generalize r y x y' x' = c
    lib_ring
  rw [e] at p
  rw [← sq2 K w ly u lx P sh, ← tr2 K w ly u lx P]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ p) (to_sub K O _ _ a)) (nn_add K O _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ mn)) (to_sub K O _ _ he))) ?_
  generalize J4 K w ly u lx (fun y x y' x' => K.mul (K.mul (P y y x) (P y' y' x')) (r y x y' x')) = z1
  generalize J4 K w ly u lx (fun y x y' x' => K.mul (P y y x) (P y' y' x')) = z2
  generalize J4 K w ly u lx (fun y x y' x' => K.mul (P y y' x) (P y' y x')) = z3
  generalize J4 K w ly u lx J = z4
  lib_ring
end

/-! ## one Gaussian mode -/

section
variable (A C : R)

/-- the step -/
def q (x y : R) : R := K.add (K.mul A (K.add (K.mul x x) (K.mul y y))) (K.neg (K.mul (K.add C C) (K.mul x y)))
/-- its bilinear form -/
def b (x y x' y' : R) : R := K.add (K.mul A (K.add (K.mul x x') (K.mul y y'))) (K.neg (K.mul C (K.add (K.mul x y') (K.mul y x'))))

/-- the action of a path, n steps -/
def Sa (g : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (Sa g n) (q K A C (g n) (g (n + 1)))
def Sb (g f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (Sb g f n) (b K A C (g n) (g (n + 1)) (f n) (f (n + 1)))

theorem exp (g f : Nat → R) : ∀ n, Sa K A C (fun t => K.add (g t) (K.add (f t) (f t))) n =
    K.add (Sa K A C g n) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (Sb K A C g f n) (Sb K A C f f n)))
  | 0 => by
    show K.zero = K.add K.zero (K.mul _ (K.add K.zero K.zero))
    lib_ring
  | n + 1 => by
    show K.add (Sa K A C (fun t => K.add (g t) (K.add (f t) (f t))) n) _ = K.add (K.add (Sa K A C g n) _) (K.mul _ (K.add (K.add (Sb K A C g f n) _) (K.add (Sb K A C f f n) _)))
    rw [exp g f n]
    unfold q b
    dsimp only
    lib_ring

/-- **only the two ends are left** -/
theorem cross (g f : Nat → R) (f0 : f 0 = K.zero) (cl : ∀ t, K.add (K.mul C (f (t + 2))) (K.mul C (f t)) = K.mul (K.add A A) (f (t + 1))) : ∀ n,
    Sb K A C g f (n + 1) = K.add (K.mul (g (n + 1)) (K.add (K.mul A (f (n + 1))) (K.neg (K.mul C (f n))))) (K.neg (K.mul C (K.mul (g 0) (f 1))))
  | 0 => by
    show K.add K.zero (b K A C (g 0) (g 1) (f 0) (f 1)) = K.add (K.mul (g 1) (K.add (K.mul A (f 1)) (K.neg (K.mul C (f 0))))) (K.neg (K.mul C (K.mul (g 0) (f 1))))
    unfold b
    rw [f0]
    lib_ring
  | n + 1 => by
    show K.add (Sb K A C g f (n + 1)) (b K A C (g (n + 1)) (g (n + 2)) (f (n + 1)) (f (n + 2))) = _
    rw [cross g f f0 cl n]
    have c := cl n
    have e : K.add (K.add (K.mul (g (n + 1)) (K.add (K.mul A (f (n + 1))) (K.neg (K.mul C (f n))))) (K.neg (K.mul C (K.mul (g 0) (f 1))))) (b K A C (g (n + 1)) (g (n + 2)) (f (n + 1)) (f (n + 2))) =
        K.add (K.add (K.mul (g (n + 2)) (K.add (K.mul A (f (n + 2))) (K.neg (K.mul C (f (n + 1)))))) (K.neg (K.mul C (K.mul (g 0) (f 1)))))
          (K.mul (g (n + 1)) (K.add (K.mul (K.add A A) (f (n + 1))) (K.neg (K.add (K.mul C (f (n + 2))) (K.mul C (f n)))))) := by
      unfold b
      lib_ring
    rw [e, c]
    show _ = K.add (K.mul (g (n + 2)) (K.add (K.mul A (f (n + 2))) (K.neg (K.mul C (f (n + 1)))))) _
    lib_ring

/-- **the change of the action by the exchange, exactly** -/
theorem mode (g f : Nat → R) (n : Nat) (ρ : R) (g0 : g 0 = ρ) (g1 : g (n + 1) = ρ) (f0 : f 0 = K.zero) (f1 : f (n + 1) = K.neg ρ)
    (cl : ∀ t, K.add (K.mul C (f (t + 2))) (K.mul C (f t)) = K.mul (K.add A A) (f (t + 1))) :
    Sa K A C (fun t => K.add (g t) (K.add (f t) (f t))) (n + 1) =
      K.add (Sa K A C g (n + 1)) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul C (K.mul ρ (f 1))))) := by
  rw [exp K A C g f (n + 1), cross K A C g f f0 cl n, cross K A C f f f0 cl n, g0, g1, f0, f1]
  lib_ring

/-- **with the solution U: the change is 4 C ρ² v, v U_n = 1** -/
theorem cheb (U : Nat → R) (U0 : U 0 = K.zero) (U1 : U 1 = K.one) (hU : ∀ t, K.add (K.mul C (U (t + 2))) (K.mul C (U t)) = K.mul (K.add A A) (U (t + 1)))
    (g : Nat → R) (n : Nat) (ρ v : R) (hv : K.mul v (U (n + 1)) = K.one) (g0 : g 0 = ρ) (g1 : g (n + 1) = ρ) :
    Sa K A C (fun t => K.add (g t) (K.add (K.neg (K.mul (K.mul ρ v) (U t))) (K.neg (K.mul (K.mul ρ v) (U t))))) (n + 1) =
      K.add (Sa K A C g (n + 1)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul C (K.mul (K.mul ρ ρ) v))) := by
  have m := mode K A C g (fun t => K.neg (K.mul (K.mul ρ v) (U t))) n ρ g0 g1 (by
    show K.neg (K.mul (K.mul ρ v) (U 0)) = K.zero
    rw [U0]
    lib_ring) (by
    show K.neg (K.mul (K.mul ρ v) (U (n + 1))) = K.neg ρ
    have e : K.mul (K.mul ρ v) (U (n + 1)) = K.mul ρ (K.mul v (U (n + 1))) := by lib_ring
    rw [e, hv]
    lib_ring) (fun t => by
    show K.add (K.mul C (K.neg (K.mul (K.mul ρ v) (U (t + 2))))) (K.mul C (K.neg (K.mul (K.mul ρ v) (U t)))) = K.mul (K.add A A) (K.neg (K.mul (K.mul ρ v) (U (t + 1))))
    have e : K.add (K.mul C (K.neg (K.mul (K.mul ρ v) (U (t + 2))))) (K.mul C (K.neg (K.mul (K.mul ρ v) (U t)))) = K.neg (K.mul (K.mul ρ v) (K.add (K.mul C (U (t + 2))) (K.mul C (U t)))) := by lib_ring
    rw [e, hU t]
    lib_ring)
  refine m.trans ?_
  rw [U1]
  lib_ring
end

end FibSwap
#print axioms FibSwap.j_mo
#print axioms FibSwap.j_ad
#print axioms FibSwap.j_c
#print axioms FibSwap.prd
#print axioms FibSwap.tr2
#print axioms FibSwap.sq2
#print axioms FibSwap.loss
#print axioms FibSwap.exp
#print axioms FibSwap.cross
#print axioms FibSwap.mode
#print axioms FibSwap.cheb
