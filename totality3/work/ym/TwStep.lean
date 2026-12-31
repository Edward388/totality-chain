/-
  ym/TwStep — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 29): the coupling of the gauge field to a change of
  the background, summed over the three directions.
  In the direction μ the holonomy changes by E = C + i D (ym/TwVert), the background of b is d + e with e = −2 i D E* (d + 1), and the part of twice the
  second order of the time plaquette linear in g is 2 D Im (2 a ḡ), a term with a − b and d apart.
    dir      2 D Im (a ḡ) = − Re (ē a ḡ) + Re (ρ a ḡ), ρ = −2 i D (1 − E (1 + d̄))
    lin      **Σ_μ 2 D_μ Im (2 a_μ ḡ) = − 2 Re (q ḡ) + 2 Re (Z ḡ)**, q = Σ ē b, Z = Σ (ρ a − ē (a − b))
    rho      |ρ|² ≤ 4 D² (2 |d|² + 2 |1 − E|²) for C² + D² = 1 and |1 + d| = 1
    yre      2 Re (x ȳ) ≤ r |x|² + s |y|² for r s = 1
    step     **|a − b − d g|² + the coupling, up to s |g|² + r |Z|² on both sides, is the completed square of ym/TwAnti with λ = 1**
  So for transverse a, b the coupling λ = 1 holds with an error Z which has one factor D and one more small factor, d or a − b.  The remaining terms of
  second order (b ā, |g|² d̄ and the one with a − b and d) and those of higher order are not in this sum.  Lean 4 core only, no axioms.
-/
import ym.TwVert

namespace TwStep

open YMChain QBinom UVRec GaussLoss GaussSum
open TwMode (Cx cm ca cn cc cq re cxe dv ma cq_m)
open TwCurl (mo)
open TwFour (rs)
open TwTurn (df dv_u)
open TwAnti (st s2 anti)
open TwDrift (cq_nn yg)
open TwVert (rl)

variable {R : Type} (K : DetChain.CRing R)

/-- −2 i D (1 − E (1 + d̄)) -/
def ro (C D : R) (d : Cx R) : Cx R := cm K ⟨K.zero, K.neg (K.add D D)⟩ (ca K (rl K K.one) (cn K (cm K ⟨C, D⟩ (ca K (rl K K.one) (cc K d)))))

/-- −2 i D E* (d + 1) -/
def ed (C D : R) (d : Cx R) : Cx R := cm K (cm K ⟨K.zero, K.add (K.neg D) (K.neg D)⟩ ⟨C, K.neg D⟩) (ca K d (rl K K.one))

/-- **one direction** -/
theorem dir (C D : R) (d a g : Cx R) : K.mul (K.add D D) (cm K a (cc K g)).b = K.add (K.neg (re K (cm K (cc K (ed K C D d)) a) g)) (re K (cm K (ro K C D d) a) g) := by
  cases d
  cases a
  cases g
  dsimp only [ed, ro, cm, ca, cn, cc, re, rl]
  lib_ring

/-- ρ a − ē (a − b) -/
def z1 (C D : R) (d a b : Cx R) : Cx R := ca K (cm K (ro K C D d) a) (cn K (cm K (cc K (ed K C D d)) (df K a b)))

theorem dir2 (C D : R) (d a b g : Cx R) : K.mul (K.add D D) (cm K (ca K a a) (cc K g)).b =
    K.add (K.neg (K.add (re K (cm K (cc K (ed K C D d)) b) g) (re K (cm K (cc K (ed K C D d)) b) g))) (K.add (re K (z1 K C D d a b) g) (re K (z1 K C D d a b) g)) := by
  have e : K.mul (K.add D D) (cm K (ca K a a) (cc K g)).b = K.add (K.mul (K.add D D) (cm K a (cc K g)).b) (K.mul (K.add D D) (cm K a (cc K g)).b) := by
    cases a
    cases g
    dsimp only [ca, cm, cc]
    lib_ring
  rw [e, dir K C D d a g]
  unfold z1
  generalize cc K (ed K C D d) = x
  generalize ro K C D d = r
  cases x
  cases r
  cases a
  cases b
  cases g
  dsimp only [re, cm, ca, cn, df, mo]
  lib_ring

section
variable (C1 C2 C3 D1 D2 D3 : R) (d1 d2 d3 a1 a2 a3 b1 b2 b3 : Cx R)

/-- Σ (ρ a − ē (a − b)) -/
def zz : Cx R := ca K (ca K (z1 K C1 D1 d1 a1 b1) (z1 K C2 D2 d2 a2 b2)) (z1 K C3 D3 d3 a3 b3)

/-- the part of the plaquettes linear in g -/
def lk (g : Cx R) : R := K.add (K.mul (K.add D1 D1) (cm K (ca K a1 a1) (cc K g)).b)
  (K.add (K.mul (K.add D2 D2) (cm K (ca K a2 a2) (cc K g)).b) (K.mul (K.add D3 D3) (cm K (ca K a3 a3) (cc K g)).b))

/-- **the sum over the directions** -/
theorem lin (g : Cx R) : lk K D1 D2 D3 a1 a2 a3 g =
    K.add (K.neg (K.add (re K (dv K (ed K C1 D1 d1) (ed K C2 D2 d2) (ed K C3 D3 d3) b1 b2 b3) g) (re K (dv K (ed K C1 D1 d1) (ed K C2 D2 d2) (ed K C3 D3 d3) b1 b2 b3) g)))
      (K.add (re K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g) (re K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g)) := by
  unfold lk zz dv
  rw [dir2 K C1 D1 d1 a1 b1 g, dir2 K C2 D2 d2 a2 b2 g, dir2 K C3 D3 d3 a3 b3 g, TwMode.re_a, TwMode.re_a, TwMode.re_a, TwMode.re_a]
  generalize re K (cm K (cc K (ed K C1 D1 d1)) b1) g = x1
  generalize re K (cm K (cc K (ed K C2 D2 d2)) b2) g = x2
  generalize re K (cm K (cc K (ed K C3 D3 d3)) b3) g = x3
  generalize re K (z1 K C1 D1 d1 a1 b1) g = y1
  generalize re K (z1 K C2 D2 d2 a2 b2) g = y2
  generalize re K (z1 K C3 D3 d3 a3 b3) g = y3
  lib_ring

variable (O : ORing K)

theorem yre (r s : R) (h : K.mul r s = K.one) (r0 : O.le K.zero r) (x y : Cx R) : O.le (K.add (re K x y) (re K x y)) (K.add (K.mul r (cq K x)) (K.mul s (cq K y))) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ r0 (cq_nn K O (ca K x (cn K (rs K s y))))) ?_
  cases x with | mk x x' =>
  cases y with | mk y y' =>
  dsimp only [re, cq, ca, cn, rs]
  have e : K.mul r (K.add (K.mul (K.add x (K.neg (K.mul s y))) (K.add x (K.neg (K.mul s y)))) (K.mul (K.add x' (K.neg (K.mul s y'))) (K.add x' (K.neg (K.mul s y'))))) =
      K.add (K.add (K.mul r (K.add (K.mul x x) (K.mul x' x'))) (K.mul (K.mul r s) (K.mul s (K.add (K.mul y y) (K.mul y' y')))))
        (K.neg (K.mul (K.mul r s) (K.add (K.add (K.mul x y) (K.mul x' y')) (K.add (K.mul x y) (K.mul x' y'))))) := by lib_ring
  rw [e, h]
  lib_ring

theorem yrn (r s : R) (h : K.mul r s = K.one) (r0 : O.le K.zero r) (x y : Cx R) : O.le (K.neg (K.add (re K x y) (re K x y))) (K.add (K.mul r (cq K x)) (K.mul s (cq K y))) := by
  have p := yre K O r s h r0 (cn K x) y
  have a : re K (cn K x) y = K.neg (re K x y) := by
    dsimp only [re, cn]
    lib_ring
  have b : cq K (cn K x) = cq K x := TwDrift.cq_n K x
  rw [a, b] at p
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) p

/-- **the size of ρ** -/
theorem rho (C D : R) (h : K.add (K.mul C C) (K.mul D D) = K.one) (h1 : O.le K.zero K.one) (d : Cx R) (hd : cq K (ca K (rl K K.one) (cc K d)) = K.one) :
    O.le (cq K (ro K C D d)) (K.mul (K.mul (K.add D D) (K.add D D)) (K.add (K.mul (K.add K.one K.one) (cq K d)) (K.mul (K.add K.one K.one) (cq K (ca K (rl K K.one) (cn K ⟨C, D⟩)))))) := by
  have a : cq K (ro K C D d) = K.mul (K.mul (K.add D D) (K.add D D)) (cq K (ca K (rl K K.one) (cn K (cm K ⟨C, D⟩ (ca K (rl K K.one) (cc K d)))))) := by
    unfold ro
    generalize ca K (rl K K.one) (cn K (cm K ⟨C, D⟩ (ca K (rl K K.one) (cc K d)))) = x
    cases x
    dsimp only [cq, cm]
    lib_ring
  have b : ca K (rl K K.one) (cn K (cm K ⟨C, D⟩ (ca K (rl K K.one) (cc K d)))) = ca K (cn K (cc K d)) (cm K (ca K (rl K K.one) (cn K ⟨C, D⟩)) (ca K (rl K K.one) (cc K d))) := by
    cases d
    apply cxe
    · dsimp only [ca, cm, cn, cc, rl]
      lib_ring
    · dsimp only [ca, cm, cn, cc, rl]
      lib_ring
  have i : K.mul K.one K.one = K.one := by lib_ring
  have y := yg K O K.one K.one i h1 (cn K (cc K d)) (cm K (ca K (rl K K.one) (cn K ⟨C, D⟩)) (ca K (rl K K.one) (cc K d)))
  have m : ∀ x z : Cx R, cq K (cm K x z) = K.mul (cq K x) (cq K z) := fun x z => by
    cases x
    cases z
    dsimp only [cq, cm]
    lib_ring
  have c : cq K (cn K (cc K d)) = cq K d := by
    dsimp only [cq, cn, cc]
    lib_ring
  rw [m, hd, c] at y
  rw [a, b]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (K.add D D)) (to_sub K O _ _ y)) ?_
  generalize cq K (ca K (cn K (cc K d)) (cm K (ca K (rl K K.one) (cn K ⟨C, D⟩)) (ca K (rl K K.one) (cc K d)))) = u
  generalize cq K d = v
  generalize cq K (ca K (rl K K.one) (cn K ⟨C, D⟩)) = w
  lib_ring

variable (w : R) (hw : K.mul (ma K d1 d2 d3) w = K.one) (ht : dv K d1 d2 d3 a1 a2 a3 = ⟨K.zero, K.zero⟩)
  (hu : dv K (ca K d1 (ed K C1 D1 d1)) (ca K d2 (ed K C2 D2 d2)) (ca K d3 (ed K C3 D3 d3)) b1 b2 b3 = ⟨K.zero, K.zero⟩)

/-- the completed square with λ = 1 -/
def sq2 (g : Cx R) : R := K.add (K.add (ma K (df K a1 b1) (df K a2 b2) (df K a3 b3))
    (K.mul (ma K d1 d2 d3) (cq K (ca K (rs K (K.mul (K.add K.one K.one) w) (dv K (ed K C1 D1 d1) (ed K C2 D2 d2) (ed K C3 D3 d3) b1 b2 b3)) (cm K (mo K) g)))))
  (K.neg (K.mul (fo K) (K.mul w (cq K (dv K (ed K C1 D1 d1) (ed K C2 D2 d2) (ed K C3 D3 d3) b1 b2 b3)))))

include hw ht hu in
theorem eqn (g : Cx R) : K.add (st K d1 d2 d3 (df K a1 b1) (df K a2 b2) (df K a3 b3) g) (lk K D1 D2 D3 a1 a2 a3 g) =
    K.add (sq2 K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3 w g)
      (K.add (re K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g) (re K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g)) := by
  have p := anti K d1 d2 d3 w hw _ _ _ a1 a2 a3 b1 b2 b3 ht hu g
  rw [lin K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3 g]
  unfold sq2
  rw [← p]
  unfold s2
  generalize st K d1 d2 d3 (df K a1 b1) (df K a2 b2) (df K a3 b3) g = s
  generalize re K (dv K (ed K C1 D1 d1) (ed K C2 D2 d2) (ed K C3 D3 d3) b1 b2 b3) g = x
  generalize re K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g = y
  generalize K.mul (fo K) (K.mul w (cq K (dv K (ed K C1 D1 d1) (ed K C2 D2 d2) (ed K C3 D3 d3) b1 b2 b3))) = z
  lib_ring

include hw ht hu in
/-- **the step with its coupling is the completed square up to an error on both sides** -/
theorem step (r s : R) (h : K.mul r s = K.one) (r0 : O.le K.zero r) (g : Cx R) :
    O.le (K.add (st K d1 d2 d3 (df K a1 b1) (df K a2 b2) (df K a3 b3) g) (lk K D1 D2 D3 a1 a2 a3 g))
      (K.add (sq2 K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3 w g) (K.add (K.mul r (cq K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3))) (K.mul s (cq K g)))) ∧
    O.le (sq2 K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3 w g)
      (K.add (K.add (st K d1 d2 d3 (df K a1 b1) (df K a2 b2) (df K a3 b3) g) (lk K D1 D2 D3 a1 a2 a3 g))
        (K.add (K.mul r (cq K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3))) (K.mul s (cq K g)))) := by
  rw [eqn K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3 w hw ht hu g]
  have p := yre K O r s h r0 (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g
  have n := yrn K O r s h r0 (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g
  revert p n
  generalize sq2 K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3 w g = q
  generalize re K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3) g = y
  generalize K.add (K.mul r (cq K (zz K C1 C2 C3 D1 D2 D3 d1 d2 d3 a1 a2 a3 b1 b2 b3))) (K.mul s (cq K g)) = e
  intro p n
  exact ⟨of_cert K O _ _ _ (to_sub K O _ _ p) (by lib_ring), of_cert K O _ _ _ (to_sub K O _ _ n) (by lib_ring)⟩
end

end TwStep
#print axioms TwStep.dir
#print axioms TwStep.dir2
#print axioms TwStep.lin
#print axioms TwStep.yre
#print axioms TwStep.yrn
#print axioms TwStep.rho
#print axioms TwStep.eqn
#print axioms TwStep.step
