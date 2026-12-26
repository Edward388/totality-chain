/-
  ym/AntiTr — T45, CL1-b3, step 4b, route 3, step 3-5b1d: the antisymmetric square of a symmetric kernel.
  For a kernel A on slices of S links, aw A is the kernel A(x1, y1) A(x2, y2) − A(x1, y2) A(x2, y1) on pairs of slices.
    aw_cmp     (aw V) ∘ (aw K) = 2 aw (V ∘ K)
    aw_pow     the powers of aw V are 2^n aw of the powers of V
    aw_tr      tr aw A = (tr A)² − tr (A ∘ A) for A symmetric
    anti_dbl   **2 ((tr K_2t)² − tr K_4t) ≤ ((tr K_t)² − tr K_2t)²** for t even
  For a list of eigenvalues this is the inequality between the second elementary symmetric functions of the λ^t and of the λ^(2t).
  No spectral theorem is used and no constant depends on S.  Lean 4 core only, no axioms.
-/
import ym.SliceDbl

namespace AntiTr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux SliceDbl
open IntCS (lin ev_lin)

/-- the value of the kernel A at (x, y) -/
abbrev kv (A : MP) (x y : Cf) : Q := evC SU2.N A (cat [x, y])

theorem as : ∀ a b d : Cf, (a ++ b) ++ d = a ++ (b ++ d)
  | [], _, _ => rfl
  | σ :: a, b, d => congrArg (List.cons σ) (as a b d)

theorem app_len {S : Nat} {x y : Cf} (hx : x.length = S) (hy : y.length = S) : (x ++ y).length = S + S := by
  have q := cat_len S [x, y] (bk_cons hx (bk_cons hy (bk_nil S)))
  have q' : (x ++ (y ++ [])).length = 2 * S := q
  rw [apnil] at q'
  rw [q']
  lib_nat

theorem int_ln (n : Nat) (d c : Q) (F H : MP) : integN SU2 haarSU2 n (lin d c F H) = ratR.add (ratR.mul d (integN SU2 haarSU2 n F)) (ratR.mul c (integN SU2 haarSU2 n H)) := by
  unfold lin
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale]
  rfl

section
variable (S : Nat)

theorem dg (A : MP) (z y : Cf) (i : Nat) (hi : i < 2) (hz : z.length = S) (hy : y.length = S) (h : (nb [z, y] i).length = S) :
    evC SU2.N (pk S 2 i i A) (z ++ y) = kv A (nb [z, y] i) (nb [z, y] i) := by
  have p : evC SU2.N (pk S 2 i i A) (z ++ (y ++ [])) = _ := pk_val S [z, y] i i A (bk_cons hz (bk_cons hy (bk_nil S))) hi hi h h
  rw [apnil] at p
  exact p

/-- the integral of a product of functions of the two blocks -/
theorem int_two' (A B : MP) : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 1 B) (pk S 2 0 0 A)) = ratR.mul (tr S A) (tr S B) := by
  rw [int_iL S S, int_eq S _ (mpScale (tr S A) [] (pk S 1 0 0 B)) (fun y hy uy => ?_), HaarGenS.integN_scale]
  · rfl
  · rw [iL_mul S (pk S 2 1 1 B) _ y (evC SU2.N B (cat [y, y])) (fun z hz _ => dg S B z y 1 (Nat.lt_succ_self 1) hz hy hy), HaarGenE.evC_scale0 SU2, pk1 S B y hy]
    refine (ratR.mul_comm _ _).trans (congrArg (fun t => ratR.mul t _) ?_)
    rw [iL_fz]
    refine int_eq S _ _ (fun z hz _ => ?_)
    rw [fz_val S y z _ hz, pk1 S A z hz]
    exact dg S A z y 0 (Nat.succ_pos 1) hz hy hz

/-- the kernel V(x, z) K(w, y) of (z, w) -/
def al (V K : MP) (x y : Cf) : MP := fz (S + S) (cat [x, y]) (mpMul (pk S 4 2 0 V) (pk S 4 1 3 K))

theorem al_val (V K : MP) (x y z : Cf) (hx : x.length = S) (hy : y.length = S) (hz : z.length = S) : kv (al S V K x y) z z = ratR.mul (kv V x z) (kv K z y) := by
  have b := b4 hz hz hx hy
  have e : cat [z, z] ++ cat [x, y] = cat [z, z, x, y] := by
    show (z ++ (z ++ [])) ++ cat [x, y] = z ++ (z ++ cat [x, y])
    rw [apnil, as]
  have p : evC SU2.N (pk S 4 2 0 V) (cat [z, z, x, y]) = kv V x z := pk_val S [z, z, x, y] 2 0 V b (show 2 < 4 by decide) (show 0 < 4 by decide) hx hz
  have q : evC SU2.N (pk S 4 1 3 K) (cat [z, z, x, y]) = kv K z y := pk_val S [z, z, x, y] 1 3 K b (show 1 < 4 by decide) (show 3 < 4 by decide) hz hy
  unfold al kv
  rw [fz_val (S + S) (cat [x, y]) (cat [z, z]) _ ((cat_len S [z, z] (bk_cons hz (bk_cons hz (bk_nil S)))).trans (show 2 * S = S + S by lib_nat)), e, evC_mul SU2, p, q]
  rfl

theorem al_tr (V K : MP) (x y : Cf) (hx : x.length = S) (hy : y.length = S) : tr S (al S V K x y) = kv (cmp S V K) x y := by
  unfold kv cmp tr
  rw [iL_fz]
  refine int_eq S _ _ (fun z hz _ => ?_)
  rw [pk1 S _ z hz, fz_val S (cat [x, y]) z _ hz, cmp_in S V K z x y hz hx hy]
  exact al_val S V K x y z hx hy hz

/-! ## the antisymmetric square -/

/-- A(x1, y1) A(x2, y2) − A(x1, y2) A(x2, y1) -/
def aw (A : MP) : MP := lin ratR.one (ratR.neg ratR.one) (mpMul (pk S 4 0 2 A) (pk S 4 1 3 A)) (mpMul (pk S 4 0 3 A) (pk S 4 1 2 A))

/-- the two by two minor -/
def mn (a b c d : Q) : Q := ratR.add (ratR.mul a b) (ratR.neg (ratR.mul c d))

theorem aw_val (A : MP) (x x' y y' : Cf) (hx : x.length = S) (hx' : x'.length = S) (hy : y.length = S) (hy' : y'.length = S) :
    kv (aw S A) (x ++ x') (y ++ y') = mn (kv A x y) (kv A x' y') (kv A x y') (kv A x' y) := by
  have b := b4 hx hx' hy hy'
  have e : cat [x ++ x', y ++ y'] = cat [x, x', y, y'] := by
    show (x ++ x') ++ ((y ++ y') ++ []) = x ++ (x' ++ (y ++ (y' ++ [])))
    rw [as, as]
  have p1 : evC SU2.N (pk S 4 0 2 A) (cat [x, x', y, y']) = kv A x y := pk_val S [x, x', y, y'] 0 2 A b (show 0 < 4 by decide) (show 2 < 4 by decide) hx hy
  have p2 : evC SU2.N (pk S 4 1 3 A) (cat [x, x', y, y']) = kv A x' y' := pk_val S [x, x', y, y'] 1 3 A b (show 1 < 4 by decide) (show 3 < 4 by decide) hx' hy'
  have p3 : evC SU2.N (pk S 4 0 3 A) (cat [x, x', y, y']) = kv A x y' := pk_val S [x, x', y, y'] 0 3 A b (show 0 < 4 by decide) (show 3 < 4 by decide) hx hy'
  have p4 : evC SU2.N (pk S 4 1 2 A) (cat [x, x', y, y']) = kv A x' y := pk_val S [x, x', y, y'] 1 2 A b (show 1 < 4 by decide) (show 2 < 4 by decide) hx' hy
  unfold aw
  show evC SU2.N _ (cat [x ++ x', y ++ y']) = _
  rw [e, ev_lin, evC_mul SU2, evC_mul SU2, p1, p2, p3, p4]
  show ratR.add (ratR.mul ratR.one (ratR.mul (kv A x y) (kv A x' y'))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (kv A x y') (kv A x' y))) = _
  unfold mn
  lib_ring

theorem aw_sy (A : MP) (hA : Sy S A) : Sy (S + S) (aw S A) := fun x y hx hy ux uy => by
  obtain ⟨x1, x2, ex, h1, h2, u1, u2⟩ := split S S x hx ux
  obtain ⟨y1, y2, ey, k1, k2, v1, v2⟩ := split S S y hy uy
  rw [ex, ey]
  refine (aw_val S A x1 x2 y1 y2 h1 h2 k1 k2).trans (Eq.trans ?_ (aw_val S A y1 y2 x1 x2 k1 k2 h1 h2).symm)
  have a := hA x1 y1 h1 k1 u1 v1
  have b := hA x2 y2 h2 k2 u2 v2
  have c := hA x1 y2 h1 k2 u1 v2
  have d := hA x2 y1 h2 k1 u2 v1
  unfold kv
  rw [a, b, c, d]
  unfold mn
  lib_ring

/-- a multiple of a kernel -/
def sc (p : Q) (A : MP) : MP := lin p ratR.zero A A

theorem sc_val (p : Q) (A : MP) (c : Cf) : evC SU2.N (sc p A) c = ratR.mul p (evC SU2.N A c) := by
  unfold sc
  rw [ev_lin]
  lib_ring

theorem mn4 (a b c d a' b' c' d' : Q) :
    ratR.mul (mn a b c d) (mn a' b' c' d') = ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul (ratR.mul b b') (ratR.mul a a'))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul b d') (ratR.mul a c')))))
      (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul ratR.one (ratR.mul (ratR.mul c b') (ratR.mul d a'))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul c d') (ratR.mul d c'))))) := by
  unfold mn
  lib_ring

/-- **the composition of two antisymmetric squares** -/
theorem aw_cmp (V K : MP) : VE (S + S) (cmp (S + S) (aw S V) (aw S K)) (sc (ratR.add ratR.one ratR.one) (aw S (cmp S V K))) := fun x y hx hy ux uy => by
  obtain ⟨x1, x2, ex, h1, h2, _, _⟩ := split S S x hx ux
  obtain ⟨y1, y2, ey, k1, k2, _, _⟩ := split S S y hy uy
  rw [sc_val]
  have r := aw_val S (cmp S V K) x1 x2 y1 y2 h1 h2 k1 k2
  rw [← ex, ← ey] at r
  refine Eq.trans ?_ (congrArg (ratR.mul (ratR.add ratR.one ratR.one)) r).symm
  have T := fun A B : MP => int_two' S A B
  unfold cmp
  rw [iL_fz]
  refine (int_eq (S + S) _ (lin ratR.one (ratR.neg ratR.one)
    (lin ratR.one (ratR.neg ratR.one) (mpMul (pk S 2 1 1 (al S V K x2 y2)) (pk S 2 0 0 (al S V K x1 y1))) (mpMul (pk S 2 1 1 (al S V K x2 y1)) (pk S 2 0 0 (al S V K x1 y2))))
    (lin ratR.one (ratR.neg ratR.one) (mpMul (pk S 2 1 1 (al S V K x1 y2)) (pk S 2 0 0 (al S V K x2 y1))) (mpMul (pk S 2 1 1 (al S V K x1 y1)) (pk S 2 0 0 (al S V K x2 y2)))))
    (fun z hz uz => ?_)).trans ?_
  · obtain ⟨z1, z2, ez, l1, l2, _, _⟩ := split S S z hz uz
    have d0 : ∀ a b : Cf, a.length = S → b.length = S → evC SU2.N (pk S 2 0 0 (al S V K a b)) (z1 ++ z2) = ratR.mul (kv V a z1) (kv K z1 b) := fun a b ha hb =>
      (dg S _ z1 z2 0 (Nat.succ_pos 1) l1 l2 l1).trans (al_val S V K a b z1 ha hb l1)
    have d1 : ∀ a b : Cf, a.length = S → b.length = S → evC SU2.N (pk S 2 1 1 (al S V K a b)) (z1 ++ z2) = ratR.mul (kv V a z2) (kv K z2 b) := fun a b ha hb =>
      (dg S _ z1 z2 1 (Nat.lt_succ_self 1) l1 l2 l2).trans (al_val S V K a b z2 ha hb l2)
    rw [fz_val (S + S) (cat [x, y]) z _ hz, cmp_in (S + S) _ _ z x y hz hx hy, ev_lin, ev_lin, ev_lin, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, ez,
      d0 x1 y1 h1 k1, d0 x1 y2 h1 k2, d0 x2 y1 h2 k1, d0 x2 y2 h2 k2, d1 x1 y1 h1 k1, d1 x1 y2 h1 k2, d1 x2 y1 h2 k1, d1 x2 y2 h2 k2, ex, ey]
    have a := aw_val S V x1 x2 z1 z2 h1 h2 l1 l2
    have b := aw_val S K z1 z2 y1 y2 l1 l2 k1 k2
    refine (congrArg (fun t => ratR.mul t _) a).trans ((congrArg (ratR.mul _) b).trans ?_)
    exact mn4 _ _ _ _ _ _ _ _
  · rw [int_ln, int_ln, int_ln, T, T, T, T, al_tr S V K x1 y1 h1 k1, al_tr S V K x1 y2 h1 k2, al_tr S V K x2 y1 h2 k1, al_tr S V K x2 y2 h2 k2]
    show _ = ratR.mul (ratR.add ratR.one ratR.one) (mn (kv (cmp S V K) x1 y1) (kv (cmp S V K) x2 y2) (kv (cmp S V K) x1 y2) (kv (cmp S V K) x2 y1))
    generalize kv (cmp S V K) x1 y1 = a
    generalize kv (cmp S V K) x2 y2 = b
    generalize kv (cmp S V K) x1 y2 = c
    generalize kv (cmp S V K) x2 y1 = d
    unfold mn
    lib_ring

/-- **the powers of the antisymmetric square** -/
theorem aw_pow (V : MP) : ∀ n, VE (S + S) (kp (S + S) (aw S V) (n + 1)) (sc (p2 n) (aw S (kp S V (n + 1))))
  | 0 => aw_cmp S V V
  | n + 1 => fun x y hx hy ux uy => by
    refine (cmp_ext (S + S) _ _ _ _ (ve_refl _ _) (aw_pow V n) x y hx hy ux uy).trans ?_
    unfold sc
    rw [cmp_r (S + S) (p2 n) ratR.zero (aw S V) _ _ x y hx hy ux uy, ev_lin, aw_cmp S V (kp S V (n + 1)) x y hx hy ux uy, sc_val, ev_lin]
    show _ = ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (p2 n)) (evC SU2.N (aw S (cmp S V (kp S V (n + 1)))) (cat [x, y]))) (ratR.mul ratR.zero (evC SU2.N (aw S (cmp S V (kp S V (n + 1)))) (cat [x, y])))
    generalize evC SU2.N (aw S (cmp S V (kp S V (n + 1)))) (cat [x, y]) = v
    generalize p2 n = p
    lib_ring

/-- **its trace** -/
theorem aw_tr (A : MP) (hA : Sy S A) : tr (S + S) (aw S A) = ratR.add (ratR.mul (tr S A) (tr S A)) (ratR.neg (tr S (cmp S A A))) := by
  have e : tr (S + S) (aw S A) = integN SU2 haarSU2 (S + S) (lin ratR.one (ratR.neg ratR.one) (mpMul (pk S 2 1 1 A) (pk S 2 0 0 A)) (mpMul A A)) := by
    refine int_eq (S + S) _ _ (fun z hz uz => ?_)
    obtain ⟨z1, z2, ez, l1, l2, u1, u2⟩ := split S S z hz uz
    have c : z1 ++ z2 = cat [z1, z2] := by
      show z1 ++ z2 = z1 ++ (z2 ++ [])
      rw [apnil]
    have q : evC SU2.N A (z1 ++ z2) = kv A z1 z2 := congrArg (evC SU2.N A) c
    have s : kv A z2 z1 = kv A z1 z2 := hA z2 z1 l2 l1 u2 u1
    rw [pk1 (S + S) _ z hz, ez, ev_lin, evC_mul SU2, evC_mul SU2, q]
    refine (aw_val S A z1 z2 z1 z2 l1 l2 l1 l2).trans ?_
    have d0 : evC SU2.N (pk S 2 0 0 A) (z1 ++ z2) = kv A z1 z1 := dg S A z1 z2 0 (Nat.succ_pos 1) l1 l2 l1
    have d1 : evC SU2.N (pk S 2 1 1 A) (z1 ++ z2) = kv A z2 z2 := dg S A z1 z2 1 (Nat.lt_succ_self 1) l1 l2 l2
    rw [d0, d1, s]
    show mn (kv A z1 z1) (kv A z2 z2) (kv A z1 z2) (kv A z1 z2) = ratR.add (ratR.mul ratR.one (ratR.mul (kv A z2 z2) (kv A z1 z1))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (kv A z1 z2) (kv A z1 z2)))
    unfold mn
    lib_ring
  rw [e, int_ln, int_two' S A A, tr_cmp S A A hA]
  lib_ring

theorem sc_tr (p : Q) (A : MP) : tr S (sc p A) = ratR.mul p (tr S A) := by
  unfold sc
  rw [tr_lin]
  lib_ring

/-- the trace of the powers -/
theorem aw_ptr (V : MP) (hV : Sy S V) (n : Nat) : tr (S + S) (kp (S + S) (aw S V) (n + 1)) =
    ratR.mul (p2 n) (ratR.add (ratR.mul (tr S (kp S V (n + 1))) (tr S (kp S V (n + 1)))) (ratR.neg (tr S (kp S V (n + 1 + (n + 1) + 1))))) := by
  rw [tr_ext (S + S) _ _ (aw_pow S V n), sc_tr, aw_tr S _ (kp_sym S V hV (n + 1)), ← tr_ext S _ _ (kp_add S V (n + 1) (n + 1))]

/-- **the loss at twice the time**: 2 ((tr K_2t)² − tr K_4t) ≤ ((tr K_t)² − tr K_2t)², t = 2 (n + 1) -/
theorem anti_dbl (V : MP) (hV : Sy S V) (n : Nat) :
    ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (tr S (kp S V (n + n + 1 + (n + n + 1) + 1))) (tr S (kp S V (n + n + 1 + (n + n + 1) + 1))))
        (ratR.neg (tr S (kp S V (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1))))))
      (ratR.mul (ratR.add (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1)))) (ratR.neg (tr S (kp S V (n + n + 1 + (n + n + 1) + 1)))))
        (ratR.add (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1)))) (ratR.neg (tr S (kp S V (n + n + 1 + (n + n + 1) + 1)))))) := by
  have a := UVRec.to_sub ratR ratO _ _ (tr_dbl (S + S) (aw S V) (aw_sy S V hV) n)
  rw [aw_ptr S V hV (n + n + 1 + (n + n + 1)), aw_ptr S V hV (n + n)] at a
  have e : p2 (n + n + 1 + (n + n + 1)) = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (p2 (n + n)) (p2 (n + n))) := by
    rw [p2_mul, show n + n + 1 + (n + n + 1) = n + n + (n + n) + 1 + 1 by lib_nat]
    rfl
  rw [e] at a
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ (HomPos.pos_mul _ _ (p2_pos (n + n)) (p2_pos (n + n))) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  generalize tr S (kp S V (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1)) = x
  generalize tr S (kp S V (n + n + 1 + (n + n + 1) + 1)) = y
  generalize tr S (kp S V (n + n + 1)) = w
  generalize p2 (n + n) = q
  lib_ring

end

end AntiTr

#print axioms AntiTr.int_two'
#print axioms AntiTr.al_tr
#print axioms AntiTr.aw_val
#print axioms AntiTr.aw_cmp
#print axioms AntiTr.aw_pow
#print axioms AntiTr.aw_tr
#print axioms AntiTr.anti_dbl
