/-
  ym/HalfSp — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e9): the pairing of a local source with the covariant averages of a divergence, summed over all the scales.
    ss, sn   the covariant average is symmetric:  Σ F · Sⁿ G = Σ Sⁿ F · G
    mvd      **Σ F · Sⁿ (d_k' G) = Σ (d_k Sⁿ F) · G**: the difference goes to the side of the local source, without a mismatch
    am       so twice its size is at most 2^(−3j) (2 + Σ|G|²) after N_j + 4^j x0 steps
    total    **t Σ_n of these pairings, over all the steps from the first scale to the scale 2^J, is at most 262 (2 + Σ|G|²)**, for every field of unit quaternions, with no factor for the number of steps
  Without the difference each scale would give the same amount, and the sum would grow like J.  LIMIT: Σ|G|² is over the whole box, so for a field G spread over the box it is of the order of the volume;
  the decay of the correlation of G with F is still needed, and it is not treated here.  DefClos.FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CovEn
import ym.DiffKer

namespace HalfSp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap DiaMag CurvLap CurvTel BlkProd FreeDec SiteRed CovEn
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (db t5 xx Nn c_db c_t5)
open SumDec (wj)

theorem dt (u v w : V3 Q) (t : Q) : dot ratR u (ad ratR v (sc ratR t w)) = ratR.add (dot ratR u v) (ratR.mul t (dot ratR u w)) := by
  cases u
  cases v
  cases w
  dsimp only [dot, ad, sc]
  lib_ring

section
variable (l : Nat) (u : Nat → Si l → H4 Q) (hu : ∀ k x, qn ratR (u k x) = ratR.one) (t : Q)

/-- **the average is symmetric** -/
theorem ss (F G : Si l → V3 Q) : ii l F (SS l u t G) = ii l (SS l u t F) G := by
  have a : ∀ F G : Si l → V3 Q, ii l F (SS l u t G) = ratR.add (ii l F G) (ratR.mul (ratR.neg t) (ii l F (LL l u G))) := fun F G => by
    unfold ii
    rw [← psc, ← pad]
    exact pcg l _ _ (fun x => dt _ _ _ _)
  rw [ii_c l (SS l u t F) G, a, a, CovEn.sym l u F G, ii_c l F G]

theorem it_t (f : Si l → V3 Q) : ∀ n, Sn l u t (SS l u t f) n = SS l u t (Sn l u t f n)
  | 0 => rfl
  | n + 1 => congrArg (SS l u t) (it_t f n)

theorem sn (G : Si l → V3 Q) : ∀ n F, ii l F (Sn l u t G n) = ii l (Sn l u t F n) G
  | 0, _ => rfl
  | n + 1, F => by
    show ii l F (SS l u t (Sn l u t G n)) = ii l (SS l u t (Sn l u t F n)) G
    rw [ss, sn G n, it_t]

/-- **the difference goes to the other side** -/
theorem mvd (F G : Si l → V3 Q) (k : Nat) (hk : k < 4) (n : Nat) : ii l F (Sn l u t (dR l u k G) n) = ii l (dU l u k (Sn l u t F n)) G := by
  rw [sn, adj l u _ _ k hk]

/-- with weights -/
theorem wg (f G : Si l → V3 Q) (e c d : Q) (he : ratR.mul e e = ratR.one) (d0 : ratO.le ratR.zero d) (cd : ratR.mul c d = ratR.one) :
    ratO.le (ratR.add (ratR.mul e (ii l f G)) (ratR.mul e (ii l f G))) (ratR.add (ratR.mul c (nn l f)) (ratR.mul d (nn l G))) := by
  unfold ii nn
  rw [← psc, ← psc, ← psc, ← pad, ← pad]
  refine pmo l _ _ (fun x => ?_)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ d0 (nr0 ratR ratO (ad ratR (sc ratR c (f x)) (sc ratR (ratR.neg e) (G x))))) ?_
  generalize f x = a
  generalize G x = b
  have z : ratR.mul d (nr ratR (ad ratR (sc ratR c a) (sc ratR (ratR.neg e) b))) =
      ratR.add (ratR.add (ratR.mul (ratR.mul c d) (ratR.mul c (nr ratR a))) (ratR.mul (ratR.mul e e) (ratR.mul d (nr ratR b))))
        (ratR.neg (ratR.mul (ratR.mul c d) (ratR.add (ratR.mul e (dot ratR a b)) (ratR.mul e (dot ratR a b))))) := by
    cases a
    cases b
    dsimp only [nr, dot, ad, sc]
    lib_ring
  rw [z, cd, he]
  lib_ring

variable (J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i)
  (ht : ratR.mul (cN ratR x0) t = ratR.one) (F : Si l → V3 Q) (s : Si l → Q) (hM : Mj F s) (h1 : PP l s = ratR.one) (G : Si l → V3 Q) (k : Nat) (hk : k < 4)
  (e : Q) (he : ratR.mul e e = ratR.one)

/-- 2^(−3j) -/
def h3 (j : Nat) : Q := ratR.mul (hp j) (wj j)
theorem h3_0 (j : Nat) : ratO.le ratR.zero (h3 j) := ratO.mul_nonneg _ _ (hp_0 j) (SumDec.wj_0 j)

/-- twice the pairing after n steps, with a sign -/
def D2 (l : Nat) (u : Nat → Si l → H4 Q) (t : Q) (F G : Si l → V3 Q) (k : Nat) (e : Q) (n : Nat) : Q :=
  ratR.add (ratR.mul e (ii l F (Sn l u t (dR l u k G) n))) (ratR.mul e (ii l F (Sn l u t (dR l u k G) n)))
/-- 2 + Σ|G|² -/
def MM (l : Nat) (G : Si l → V3 Q) : Q := ratR.add (ratR.add ratR.one ratR.one) (nn l G)
theorem MM_0 : ratO.le ratR.zero (MM l G) := nn_add ratR ratO _ _ two_p.1 (nn_0 l G)

include hu hL h16 ht hM h1 hk he in
/-- **one step at the scale j** -/
theorem am (j : Nat) (hj : ∃ i, J = j + i) (a : Nat) : ratO.le (D2 l u t F G k e ((Nn x0 j + a) + xx x0 j)) (ratR.mul (h3 j) (MM l G)) := by
  have E := en_j l u hu J hL x0 h16 t ht F s hM h1 j hj a
  generalize (Nn x0 j + a) + xx x0 j = n at E ⊢
  have o := (DiffKer.tm (fun k => nn l (dU l u k (Sn l u t F n))) (fun _ => nn_0 l _) 4).2 k hk
  have A := ratO.le_trans _ _ _ o E
  unfold D2
  rw [mvd l u t F G k hk n]
  have x := hp_e j
  have c0 : ratO.le ratR.zero (ratR.mul (cN ratR (n2 j)) (ratR.mul (cN ratR (n2 j)) (cN ratR (n2 j)))) := ratO.mul_nonneg _ _ (cn_0 _) (ratO.mul_nonneg _ _ (cn_0 _) (cn_0 _))
  have cd : ratR.mul (ratR.mul (cN ratR (n2 j)) (ratR.mul (cN ratR (n2 j)) (cN ratR (n2 j)))) (h3 j) = ratR.one := by
    have z : ratR.mul (ratR.mul (cN ratR (n2 j)) (ratR.mul (cN ratR (n2 j)) (cN ratR (n2 j)))) (h3 j) =
        ratR.mul (ratR.mul (cN ratR (n2 j)) (hp j)) (ratR.mul (ratR.mul (cN ratR (n2 j)) (hp j)) (ratR.mul (cN ratR (n2 j)) (hp j))) := by
      unfold h3 wj PoinLine.sq
      generalize cN ratR (n2 j) = c
      generalize hp j = h
      lib_ring
    rw [z, x]
    lib_ring
  have w := wg l (dU l u k (Sn l u t F n)) G e _ (h3 j) he (h3_0 j) cd
  refine ratO.le_trans _ _ _ w ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ A)) ?_
  have v : ratR.mul (vj j) (wj j) = ratR.mul (h3 j) (h3 j) := by
    unfold h3 vj wj PoinLine.sq
    generalize hp j = h
    lib_ring
  generalize ratR.mul (cN ratR (n2 j)) (ratR.mul (cN ratR (n2 j)) (cN ratR (n2 j))) = c at cd ⊢
  have y : ratR.mul c (ratR.add (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) (ratR.neg (nn l (dU l u k (Sn l u t F n))))) =
      ratR.add (ratR.mul c (ratR.add (ratR.mul (vj j) (wj j)) (ratR.mul (vj j) (wj j)))) (ratR.neg (ratR.mul c (nn l (dU l u k (Sn l u t F n))))) := by
    generalize nn l (dU l u k (Sn l u t F n)) = p
    generalize vj j = q
    generalize wj j = r
    lib_ring
  have y2 : ratR.mul c (ratR.add (ratR.mul (h3 j) (h3 j)) (ratR.mul (h3 j) (h3 j))) = ratR.mul (ratR.mul c (h3 j)) (ratR.add (h3 j) (h3 j)) := by
    generalize h3 j = q
    lib_ring
  rw [y, v, y2, cd]
  unfold MM
  generalize ratR.mul c (nn l (dU l u k (Sn l u t F n))) = p
  generalize nn l G = q
  generalize h3 j = r
  lib_ring

/-! ## the scales -/

/-- the first step of the scale j, and the number of its steps -/
def T0 (x0 j : Nat) : Nat := Nn x0 j + xx x0 j
def G0 (x0 j : Nat) : Nat := t5 (xx x0 (j + 1)) + (xx x0 j + xx x0 j + xx x0 j)
/-- the steps of the first j scales -/
def H0 (x0 : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => H0 x0 j + G0 x0 j

theorem T0_e (x0 : Nat) : ∀ j, T0 x0 j = T0 x0 0 + H0 x0 j
  | 0 => rfl
  | j + 1 => by
    have i := T0_e x0 j
    have a : T0 x0 (j + 1) = T0 x0 j + G0 x0 j := by
      show (Nn x0 j + t5 (xx x0 (j + 1))) + ((xx x0 j + xx x0 j) + (xx x0 j + xx x0 j)) = (Nn x0 j + xx x0 j) + (t5 (xx x0 (j + 1)) + (xx x0 j + xx x0 j + xx x0 j))
      generalize t5 (xx x0 (j + 1)) = p
      generalize xx x0 j = q
      generalize Nn x0 j = r
      lib_nat
    rw [a, i]
    exact Nat.add_assoc _ _ _

/-- 131 -/
def k1 : Q := ratR.add (ratR.mul (cN ratR 32) (cN ratR 4)) (cN ratR 3)
theorem k1_0 : ratO.le ratR.zero k1 := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (cn_0 32) (cn_0 4)) (cn_0 3)

theorem cG (j : Nat) : cN ratR (G0 x0 j) = ratR.mul k1 (cN ratR (xx x0 j)) := by
  unfold G0
  rw [SU2Char.cN_add, SU2Char.cN_add, SU2Char.cN_add, c_t5]
  show ratR.add (ratR.mul (cN ratR 32) (cN ratR (db (db (xx x0 j))))) _ = _
  rw [c_db, c_db]
  show _ = ratR.mul (ratR.add (ratR.mul (cN ratR 32) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _
  generalize cN ratR 32 = a
  generalize cN ratR (xx x0 j) = b
  lib_ring

include hu hL h16 ht hM h1 hk he in
/-- the steps of one scale -/
theorem blk (j : Nat) (hj : ∃ i, J = j + i) : ratO.le (ratR.mul t (sN (fun i => D2 l u t F G k e (T0 x0 0 + (H0 x0 j + i))) (G0 x0 j))) (ratR.mul (ratR.mul k1 (hp j)) (MM l G)) := by
  have a := PoinLine.s_mo (fun i => D2 l u t F G k e (T0 x0 0 + (H0 x0 j + i))) (fun _ => ratR.mul (h3 j) (MM l G)) (G0 x0 j) (fun i _ => by
    have p := am l u hu t J hL x0 h16 ht F s hM h1 G k hk e he j hj i
    have q : (Nn x0 j + i) + xx x0 j = T0 x0 0 + (H0 x0 j + i) := by
      rw [← Nat.add_assoc, ← T0_e]
      unfold T0
      generalize Nn x0 j = a
      generalize xx x0 j = b
      lib_nat
    rw [q] at p
    exact p)
  rw [PoinLine.s_c, cG] at a
  have b := ratO.mul_nonneg _ _ (t_0 x0 h16 t ht) (to_sub ratR ratO _ _ a)
  refine of_cert ratR ratO _ _ _ b ?_
  have x := EnDec.xw x0 t ht j
  have z : ratR.mul (ratR.mul k1 (hp j)) (MM l G) = ratR.mul (ratR.mul (ratR.mul k1 (hp j)) (MM l G)) (ratR.mul (ratR.mul t (cN ratR (xx x0 j))) (wj j)) := by
    rw [x]
    generalize ratR.mul (ratR.mul k1 (hp j)) (MM l G) = y
    lib_ring
  rw [z]
  unfold h3
  generalize sN (fun i => D2 l u t F G k e (T0 x0 0 + (H0 x0 j + i))) (G0 x0 j) = s
  generalize cN ratR (xx x0 j) = c
  generalize MM l G = m
  generalize hp j = h
  generalize wj j = w
  generalize k1 = q
  lib_ring

include hu hL h16 ht hM h1 hk he in
theorem tot (j : Nat) : (∃ i, J = j + i) → ratO.le (ratR.add (ratR.mul t (sN (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 j))) (ratR.mul (ratR.mul (ratR.add k1 k1) (hp j)) (MM l G)))
    (ratR.mul (ratR.add k1 k1) (MM l G)) := by
  induction j with
  | zero =>
    intro _
    refine R2aAbs.leq ratR ratO _ _ ?_
    show ratR.add (ratR.mul t ratR.zero) (ratR.mul (ratR.mul (ratR.add k1 k1) ratR.one) (MM l G)) = _
    generalize MM l G = m
    generalize k1 = q
    lib_ring
  | succ j ih =>
    intro hj
    have hj' : ∃ i, J = j + i := by
      obtain ⟨i, e⟩ := hj
      exact ⟨i + 1, by
        rw [e]
        lib_nat⟩
    have a := ih hj'
    have b := blk l u hu t J hL x0 h16 ht F s hM h1 G k hk e he j hj'
    have c : sN (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 (j + 1)) =
        ratR.add (sN (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 j)) (sN (fun i => D2 l u t F G k e (T0 x0 0 + (H0 x0 j + i))) (G0 x0 j)) :=
      PoinLine.s_cut (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 j) (G0 x0 j)
    have hh : ratR.add (hp (j + 1)) (hp (j + 1)) = hp j := by
      show ratR.add (ratR.mul (hp j) hf2) (ratR.mul (hp j) hf2) = hp j
      have r : ratR.add (ratR.mul (hp j) hf2) (ratR.mul (hp j) hf2) = ratR.mul (hp j) (ratR.mul (ratR.add ratR.one ratR.one) hf2) := by
        generalize hp j = x
        generalize hf2 = y
        lib_ring
      rw [r, hf_e]
      generalize hp j = x
      lib_ring
    rw [c]
    rw [← hh] at a b
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
    generalize sN (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 j) = p
    generalize sN (fun i => D2 l u t F G k e (T0 x0 0 + (H0 x0 j + i))) (G0 x0 j) = r
    generalize hp (j + 1) = h
    generalize MM l G = m
    generalize k1 = q
    lib_ring

include hu hL h16 ht hM h1 hk he in
/-- **the sum over the scales** -/
theorem total : ratO.le (ratR.mul t (sN (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 J))) (ratR.mul (ratR.add k1 k1) (MM l G)) := by
  have a := tot l u hu t J hL x0 h16 ht F s hM h1 G k hk e he J ⟨0, rfl⟩
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ k1_0 k1_0) (hp_0 J)) (MM_0 l G)) ?_) a
  generalize ratR.mul t (sN (fun i => D2 l u t F G k e (T0 x0 0 + i)) (H0 x0 J)) = x
  generalize MM l G = m
  generalize hp J = h
  generalize k1 = q
  lib_ring
end

end HalfSp
#print axioms HalfSp.dt
#print axioms HalfSp.ss
#print axioms HalfSp.it_t
#print axioms HalfSp.sn
#print axioms HalfSp.mvd
#print axioms HalfSp.wg
#print axioms HalfSp.h3_0
#print axioms HalfSp.MM_0
#print axioms HalfSp.am
#print axioms HalfSp.T0_e
#print axioms HalfSp.k1_0
#print axioms HalfSp.cG
#print axioms HalfSp.blk
#print axioms HalfSp.tot
#print axioms HalfSp.total
