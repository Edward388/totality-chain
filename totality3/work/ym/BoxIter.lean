/-
  ym/BoxIter — T45, CL1-b3, step 4b, route 3: repeated doubling of the time side for the periodic box L1 × L2 × L3 × t, L = (L1, L2, L3).
    e_low      E_(2m+2)(y) ≥ 1 for every rational y
    ker_ge     the lattice kernel of an even order is ≥ 1 at every unit configuration, and so are its powers and the flux kernel
    box_pos    X_t > 0: the hypothesis of ym/SliceIter holds for the box
    box_ratio  **if the entry condition holds with θ at t = 4(r+1), then (1 − θ_j) Z_t ≤ (1 + θ_j) Z^c_t at t = 2^j · 4(r+1), θ_j = θ^(2^j)**
  Z_t and Z^c_t are the partition functions of t time steps (the exponential truncated in every step) without and with the flux through
  the plane (0, 3).  The spatial sides L are fixed and no constant depends on it; the entry condition is a hypothesis.
  Lean 4 core only, no axioms.
-/
import ym.BoxKer
import ym.SliceIter
import ym.EvenLow

namespace BoxIter

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt
open SliceKer SliceFlux SliceTwist SliceIter LatKer BoxKer

theorem e_low (y : Q) (m : Nat) : ratO.le ratR.one (PolyJensen.E ratR y (2 * m + 2)) := by
  have a := (EvenLow.I_low ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0) one_nn HaarGenS.one_ne (mpC y) m).1
  have o : ratO.le ratR.one (ratR.mul (EvenLow.low ratR m) (EvenLow.low ratR m)) := by
    have c := SU2CharExp.cN_mono ratR ratO one_nn 1 (EvenLow.fp 0 (m + 1) * EvenLow.fp 0 (m + 1)) (Nat.mul_le_mul (EvenLow.fp_pos (m + 1) 0) (EvenLow.fp_pos (m + 1) 0))
    rw [SU2CharExp.cN_one, SU2CharExp.cN_mul] at c
    exact c
  have e : integN SU2 haarSU2 0 (Eh (mpC y) (2 * m + 2)) = PolyJensen.E ratR y (2 * m + 2) := by
    rw [integN_zeroC, eh_val, evP_C]
  exact ratO.le_trans _ _ _ o (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ e))

theorem int_ge (n : Nat) (F : MP) (h : ∀ c : Cf, c.length = n → UC c → ratO.le ratR.one (evC SU2.N F c)) : ratO.le ratR.one (integN SU2 haarSU2 n F) := by
  have e : integN SU2 haarSU2 n (mpC ratR.one) = ratR.one := HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok n) ratR.one
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ e.symm) (int_mono n _ _ (fun c hc uc => ?_))
  exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (evP_C _ _)) (h c hc uc)

/-- the kernel is ≥ 1 -/
def G1 (S : Nat) (A : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → ratO.le ratR.one (evC SU2.N A (cat [x, y]))

theorem mul_ge (a b : Q) (ha : ratO.le ratR.one a) (hb : ratO.le ratR.one b) : ratO.le ratR.one (ratR.mul a b) := by
  have a1 := UVRec.to_sub ratR ratO _ _ ha
  have b1 := UVRec.to_sub ratR ratO _ _ hb
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (DblStep.nn_add _ _ (ratO.mul_nonneg _ _ a1 b1) (DblStep.nn_add _ _ a1 b1)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem cmp_ge (S : Nat) (A B : MP) (hA : G1 S A) (hB : G1 S B) : G1 S (cmp S A B) := fun x y hx hy ux uy => by
  refine ratO.le_trans _ _ _ ?_ (R2aAbs.leq ratR ratO _ _ (iL_fz S (mpMul (pk S 3 1 0 A) (pk S 3 0 2 B)) (cat [x, y])).symm)
  refine int_ge S _ (fun z hz uz => ?_)
  rw [fz_val S _ z _ hz, cmp_in S A B z x y hz hx hy]
  exact mul_ge _ _ (hA x z hx hz ux uz) (hB z y hz hy uz uy)

theorem kp_ge (S : Nat) (V : MP) (hV : G1 S V) : ∀ n, G1 S (kp S V n)
  | 0 => hV
  | n + 1 => cmp_ge S V _ hV (kp_ge S V hV n)

theorem tr_ge (S : Nat) (A : MP) (hA : G1 S A) : ratO.le ratR.one (tr S A) := int_ge S _ (fun x hx ux => by
  rw [pk1 S A x hx]
  exact hA x x hx hx ux ux)

theorem uk_ge (S : Nat) (e : Nat → Bool) (he : Su S e) (V : MP) (hV : G1 S V) : G1 S (Uk S e V) := fun x y hx hy ux uy => by
  obtain ⟨y', uy', hy', ry⟩ := ex_R S e he y hy uy
  rw [uk_val S e V x y y' hx ry]
  exact hV x y' hx hy' ux uy'

theorem ker_ge (M S m : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) : G1 S (ker M S (2 * m + 2) g Ps Ts) := fun x y _ _ _ _ => by
  refine ratO.le_trans _ _ _ ?_ (R2aAbs.leq ratR ratO _ _ (iL_fz M (Fk M S (2 * m + 2) g Ps Ts) (cat [x, y])).symm)
  refine int_ge M _ (fun t ht _ => ?_)
  rw [fz_val M _ t _ ht]
  exact ratO.le_trans _ _ _ (e_low _ m) (R2aAbs.leq ratR ratO _ _ (eh_val _ _ _).symm)

section
variable (L : Tr) (m : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the number of links of a slice -/
def Sl : Nat := L.1 * L.2.1 * L.2.2 * 3
def Vb : MP := kerB L (2 * m + 2) g σ
/-- the kernel with the flux -/
def Ub : MP := Uk (Sl L) (ef L) (Vb L m g σ)

theorem box_pos (r : Nat) : YMChain.Pos ratR ratO (X (Sl L) (Vb L m g σ) (Ub L m g σ) r) := by
  have v : G1 (Sl L) (Vb L m g σ) := ker_ge _ _ m g _ _
  have u : G1 (Sl L) (Ub L m g σ) := uk_ge _ _ (ef_su L) _ v
  have a := tr_ge _ _ (kp_ge _ _ v (r + r + 1))
  have b := tr_ge _ _ (cmp_ge _ _ _ u (kp_ge _ _ v (r + r)))
  have s : ratO.le ratR.one (X (Sl L) (Vb L m g σ) (Ub L m g σ) r) := by
    have q := ratO.add_le_add _ _ _ _ a (ratO.le_trans _ _ _ one_nn b)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (show ratR.one = ratR.add ratR.one ratR.zero by lib_ring)) (ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_))
    unfold X Zs
    generalize tr (Sl L) (kp (Sl L) (Vb L m g σ) (r + r + 1)) = p
    generalize tr (Sl L) (cmp (Sl L) (Ub L m g σ) (kp (Sl L) (Vb L m g σ) (r + r))) = q
    lib_ring
  exact ⟨ratO.le_trans _ _ _ one_nn s, fun e => by
    rw [e] at s
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ s one_nn)⟩

/-- **the box after j doublings of the time side** -/
theorem box_ratio (θ : Q) (θ0 : ratO.le ratR.zero θ) (r : Nat) (h : En (Sl L) (Vb L m g σ) (Ub L m g σ) θ r) (j : Nat) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (sqi θ j))) (tr (Sl L) (kp (Sl L) (Vb L m g σ) (ri r j + ri r j + 1 + (ri r j + ri r j + 1) + 1))))
      (ratR.mul (ratR.add ratR.one (sqi θ j)) (tr (Sl L) (cmp (Sl L) (Ub L m g σ) (kp (Sl L) (Vb L m g σ) (ri r j + ri r j + 1 + (ri r j + ri r j + 1)))))) :=
  have hV : Sy (Sl L) (Vb L m g σ) := ker_sy _ _ _ g _ _ (ps_lt L σ) (ts_lt L)
  have hI : Inv (Sl L) (ef L) (Vb L m g σ) := ker_inv _ _ _ g _ _ (ps_lt L σ) (ts_lt L) (ef L) (ef_flat L σ)
  ratio (Sl L) (Vb L m g σ) (Ub L m g σ) hV (uk_sy _ _ (ef_su L) _ hV hI) (uk_uu _ _ (ef_su L) _ hI) (uk_uv _ _ (ef_su L) _ hI) (box_pos L m g σ) θ θ0 r h j

end

end BoxIter

#print axioms BoxIter.e_low
#print axioms BoxIter.ker_ge
#print axioms BoxIter.box_pos
#print axioms BoxIter.box_ratio
