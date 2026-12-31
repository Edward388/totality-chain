/-
  ym/TwThird — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 51): the sum over the modes with the three kinds of
  errors of ym/TwPert and ym/TwCost.
  ν (N + 1)² ≤ 1, ω (N + 1) ≤ 1: one over the square of the side and one over the side, r_j = 1/(j + 1), C ≥ 0.
    b3       the bound C (ν r_j + ω r_j² + r_j⁴) of the shell j
    both3    F ≤ A at the origin and F ≤ b3 on every shell: **cube F (N + 1) ≤ A + 104 C**
    run3     **G ≥ W nt(k + y) − b3 on every shell and G ≥ −A at k = 0:
             24 cube G (N + 1) ≥ E (24 D (Σ_{j≤N} 1/(j + 1) − 1) − Cs) − 24 (A + 104 C)**
  In units where the mode k has the chord ε |k|, ε the inverse of the side up to a factor, and with a background change e of the size of ε, the errors of
  ym/TwCost are of these kinds: U² E gives ω/n², and the terms with E² give 1/n⁴ or less.  That count is by hand and not proved here.
  HYPOTHESES as in ym/TwRun.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwCost

namespace TwThird

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwAng (ip sq3 nt)
open TwGroup (pw)
open TwOrbAll (cube)
open TwOnion (On sh)
open TwGrow (c24)
open TwErr (c26)
open TwFirst (Hy Cs)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))

/-- the bound of a shell -/
def b3 (C ν ω : R) (j : Nat) : R := K.mul C (K.add (K.add (K.mul ν (r j)) (K.mul ω (K.mul (r j) (r j)))) (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))

include r0 in
theorem b30 (C ν ω : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (ω0 : O.le K.zero ω) (j : Nat) : O.le K.zero (b3 K r C ν ω j) :=
  O.mul_nonneg _ _ C0 (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ ν0 (r0 j)) (O.mul_nonneg _ _ ω0 (O.mul_nonneg _ _ (r0 j) (r0 j))))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (r0 j) (r0 j)) (O.mul_nonneg _ _ (r0 j) (r0 j))))

include hr r0 in
/-- **one shell** -/
theorem shl3 (h1 : O.le K.zero K.one) (F : R → R → R → R) (C ν ω : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (ω0 : O.le K.zero ω) (j : Nat)
    (h : ∀ a b c, On K j a b c → O.le (F a b c) (b3 K r C ν ω j)) :
    O.le (sh K F j) (K.mul (K.mul (c26 K) C) (K.add (K.add (K.mul ν (cN K (j + 1))) (K.mul (r j) (r j))) ω)) := by
  refine O.le_trans _ _ _ (TwOnion.le K O h1 F _ (b30 K O r r0 C ν ω C0 ν0 ω0 j) j h) (R2aAbs.leq K O _ _ ?_)
  have e := TwErr.hr' K r hr j
  have n1 : cN K (j + 1) = K.add (cN K j) K.one := by
    show K.add K.one (cN K j) = _
    generalize cN K j = n
    lib_ring
  rw [n1]
  show K.mul (K.mul (c26 K) (K.mul (K.add (cN K j) K.one) (K.add (cN K j) K.one))) (b3 K r C ν ω j) = _
  unfold b3
  revert e
  generalize K.add (cN K j) K.one = n
  generalize r j = u
  generalize c26 K = c
  intro e
  have f : K.mul (K.mul c (K.mul n n)) (K.mul C (K.add (K.add (K.mul ν u) (K.mul ω (K.mul u u))) (K.mul (K.mul u u) (K.mul u u)))) =
      K.mul (K.mul c C) (K.add (K.add (K.mul (K.mul ν n) (K.mul n u)) (K.mul (K.mul (K.mul n u) (K.mul n u)) (K.mul u u))) (K.mul ω (K.mul (K.mul n u) (K.mul n u)))) := by lib_ring
  rw [f, e]
  lib_ring

/-- the sum of the bounds -/
theorem spl (c ν ω : R) (n : Nat) : Hr K (fun j => K.mul c (K.add (K.add (K.mul ν (cN K (j + 1))) (K.mul (r j) (r j))) ω)) n =
    K.mul c (K.add (K.add (K.mul ν (Hr K (fun j => cN K (j + 1)) n)) (Hr K (fun j => K.mul (r j) (r j)) n)) (K.mul ω (cN K n))) := by
  induction n with
  | zero =>
    show K.zero = K.mul c (K.add (K.add (K.mul ν K.zero) K.zero) (K.mul ω K.zero))
    lib_ring
  | succ n ih =>
    show K.add (Hr K (fun j => K.mul c (K.add (K.add (K.mul ν (cN K (j + 1))) (K.mul (r j) (r j))) ω)) n) (K.mul c (K.add (K.add (K.mul ν (cN K (n + 1))) (K.mul (r n) (r n))) ω)) =
      K.mul c (K.add (K.add (K.mul ν (K.add (Hr K (fun j => cN K (j + 1)) n) (cN K (n + 1)))) (K.add (Hr K (fun j => K.mul (r j) (r j)) n) (K.mul (r n) (r n)))) (K.mul ω (K.add K.one (cN K n))))
    rw [ih]
    generalize Hr K (fun j => cN K (j + 1)) n = s1
    generalize Hr K (fun j => K.mul (r j) (r j)) n = s2
    generalize cN K (n + 1) = n'
    generalize cN K n = m
    generalize r n = u
    lib_ring

/-- the constant A + 104 C -/
def tb (A C : R) : R := K.add A (K.mul (K.mul (c26 K) C) (fo K))

include hr r0 in
/-- **three kinds of errors** -/
theorem both3 (h1 : O.le K.zero K.one) (F : R → R → R → R) (A C ν ω : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (ω0 : O.le K.zero ω) (N : Nat)
    (hν : O.le (K.mul ν (K.mul (cN K (N + 1)) (cN K (N + 1)))) K.one) (hω : O.le (K.mul ω (cN K (N + 1))) K.one)
    (o : O.le (F K.zero K.zero K.zero) A) (h : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (F a b c) (b3 K r C ν ω j)) :
    O.le (cube K F (N + 1)) (tb K A C) := by
  have cc := O.mul_nonneg _ _ (TwErr.c260 K O h1) C0
  have a := TwOrbAll.Hr_le K O _ _ (N + 1) (N + 1) (Nat.le_refl _) (fun j hj => shl3 K O r hr r0 h1 F C ν ω C0 ν0 ω0 j (h j hj))
  rw [spl] at a
  have b := O.mul_nonneg _ _ ν0 (to_sub K O _ _ (TwErr.lin K O h1 (N + 1)))
  have s := TwErr.sec K O r hr r0 h1 N
  rw [TwOnion.tele]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ o) (to_sub K O _ _ a))
    (O.mul_nonneg _ _ cc (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ b (to_sub K O _ _ hν)) (nn_add K O _ _ (to_sub K O _ _ s) (r0 N))) (to_sub K O _ _ hω)))) ?_
  unfold tb
  generalize Hr K (fun j => cN K (j + 1)) (N + 1) = s1
  generalize Hr K (fun j => K.mul (r j) (r j)) (N + 1) = s2
  generalize Hr K (fun j => sh K F j) (N + 1) = s3
  generalize F K.zero K.zero K.zero = f0
  generalize K.mul (c26 K) C = c
  generalize cN K (N + 1) = n
  generalize r N = u
  unfold fo tw
  lib_ring

variable (d1 d2 d3 α β : R)

include hr r0 in
/-- **the sum over the modes with three kinds of errors** -/
theorem run3 (h1 : O.le K.zero K.one) (a0 : O.le K.zero α) (b0 : O.le K.zero β)
    (D0 : O.le K.zero (K.add (K.add α α) (K.neg β))) (y1 y2 y3 : R) (h2 : Hy K O y1) (h3 : Hy K O y2) (h4 : Hy K O y3) (S W : R → R → R → R)
    (hT : ∀ a b c, O.le (fo K) (sq3 K a b c) → ∃ T w, (O.le K.zero T ∧ K.mul T T = sq3 K a b c) ∧ O.le K.zero w ∧ K.mul w (pw K T 5) = K.one)
    (hS : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (S a b c) ∧ K.mul (S a b c) (S a b c) = sq3 K (K.add a y1) (K.add b y2) (K.add c y3))
    (hW : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (W a b c) ∧ K.mul (W a b c) (pw K (S a b c) 5) = K.one) (W0 : W K.zero K.zero K.zero = K.zero)
    (N : Nat) (ν ω C A : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (ω0 : O.le K.zero ω) (hν : O.le (K.mul ν (K.mul (cN K (N + 1)) (cN K (N + 1)))) K.one)
    (hω : O.le (K.mul ω (cN K (N + 1))) K.one) (G : R → R → R → R) (g0 : O.le (K.neg A) (G K.zero K.zero K.zero))
    (hG : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (b3 K r C ν ω j))) (G a b c)) :
    O.le (K.add (K.mul (sq3 K d1 d2 d3) (K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β))))
        (K.neg (K.mul (c24 K) (tb K A C))))
      (K.mul (c24 K) (cube K G (N + 1))) := by
  have g := TwFirst.grow1 K O d1 d2 d3 α β r hr r0 h1 a0 b0 D0 y1 y2 y3 h2 h3 h4 S W hT hS hW W0 N
  have b := both3 K O r hr r0 h1
    (fun a b c => K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) A C ν ω C0 ν0 ω0 N hν hω (by
      show O.le (K.add (K.mul (W K.zero K.zero K.zero) _) (K.neg (G K.zero K.zero K.zero))) A
      rw [W0]
      refine of_cert K O _ _ _ (to_sub K O _ _ g0) ?_
      generalize G K.zero K.zero K.zero = x
      generalize nt K d1 d2 d3 α β (K.add K.zero y1) (K.add K.zero y2) (K.add K.zero y3) = z
      lib_ring) (fun j hj a b c h => of_cert K O _ _ _ (to_sub K O _ _ (hG j hj a b c h)) (by
      generalize K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3)) = v
      generalize b3 K r C ν ω j = z
      generalize G a b c = x
      lib_ring))
  have e := TwOrbAll.cube_ad K (fun a b c => K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) G (N + 1)
  rw [TwOrbAll.cube_cg K (fun a b c => K.add (K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) (G a b c))
    (fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (N + 1) (fun a b c => by
      generalize K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3)) = x
      generalize G a b c = y
      lib_ring)] at e
  rw [e] at g
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ g) (O.mul_nonneg _ _ (TwGrow.c240 K O h1) (to_sub K O _ _ b))) ?_
  generalize cube K (fun a b c => K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) (N + 1) = z1
  generalize cube K G (N + 1) = z2
  generalize tb K A C = z3
  generalize K.mul (sq3 K d1 d2 d3) (K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β))) = z4
  generalize c24 K = c
  lib_ring

end TwThird
#print axioms TwThird.b30
#print axioms TwThird.shl3
#print axioms TwThird.spl
#print axioms TwThird.both3
#print axioms TwThird.run3
