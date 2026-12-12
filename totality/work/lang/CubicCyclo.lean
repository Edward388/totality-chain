/-
  lang/CubicCyclo — T43, cycle 240: Gauss's cyclotomic number (0, 0) of order 3.

  p = 6n + 7, J = a + bω. N(u) = #{x³ = u} ∈ {1, 3, 0}, so #{x³ + y³ = 1} = 3 + 3 + 9 M, M = #{a : a, 1 − a nonzero cubes}; with
  FermatCubic (#{x³ + y³ = 1} = p − 2 + (2a − b)):
      cyclo00_3    9 M = p − 8 + (2a − b)         (Gauss: (0,0)₃ = (p − 8 + L)/9, 4p = L² + 27M², L ≡ 1 mod 3)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CubicDup
import lang.QuartPrimary

namespace CubicCyclo

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm FermatCubic
open LibRing (castZ castN)

variable (n : Nat)

def Q3 (w a : Zp (6 * n + 5 + 1)) : Int := if chi3 n w a = (1, 0) then 1 else 0

theorem g3_val (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) : g3 n w a = (delta LibInt.intR a (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w a, 0) := by
  unfold g3 Q3
  rw [CubicSextic.cb_cconj n hpr w hw1 hw3]
  by_cases ha : a = (ring (6 * n + 5 + 1)).zero
  · rw [ha, chi3_zero, ite_neg' _ _ (fun e => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e)))]
    unfold delta; rw [ite_pos' _ _ rfl]; rfl
  · unfold delta; rw [ite_neg' _ _ ha]
    rcases CubicFive.chi_cases n w a with e | e | e | e
    · rw [e, ite_neg' _ _ (fun e' => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e')))]
      exact absurd e (fun e' => by
        have h1 := CubicSextic.rho3_val n hpr a ha
        unfold chi3 at e'; rw [ite_neg' _ _ ha] at e'
        by_cases c1 : pw (ring (6 * n + 5 + 1)) a (2 * n + 2) = (ring (6 * n + 5 + 1)).one
        · rw [ite_pos' _ _ c1] at e'; exact Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e'))
        · rw [ite_neg' _ _ c1] at e'
          by_cases c2 : pw (ring (6 * n + 5 + 1)) a (2 * n + 2) = w
          · rw [ite_pos' _ _ c2] at e'; exact Nat.noConfusion (Int.ofNat.inj (congrArg Prod.snd e'))
          · rw [ite_neg' _ _ c2] at e'; exact Int.noConfusion (congrArg Prod.fst e'))
    · rw [e, ite_pos' _ _ rfl]; rfl
    · rw [e, ite_neg' _ _ (fun e' => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e')))]; rfl
    · rw [e, ite_neg' _ _ (fun e' => Int.noConfusion (congrArg Prod.fst e'))]; rfl

theorem Fc_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : Fc n = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (g3 n w (om1 n a))) (LL n) := by
  unfold Fc
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => step1 n hpr w hw1 hw3 x)]
  exact step2 n hpr w hw1 hw3 (fun a => g3 n w (om1 n a))

theorem sum_fst {A : Type} (g : A → Int × Int) : ∀ l : List A, (sumK (Cyclo3.cyc3 LibInt.intR) g l).1 = sumK LibInt.intR (fun x => (g x).1) l
  | [] => rfl
  | a :: as => by show (g a).1 + (sumK (Cyclo3.cyc3 LibInt.intR) g as).1 = _; rw [sum_fst g as]; rfl

theorem sum_dX (X : Zp (6 * n + 5 + 1) → Int) (z : Zp (6 * n + 5 + 1)) : sumK LibInt.intR (fun a => delta LibInt.intR a z * X a) (LL n) = X z :=
  FiniteRecChain.pick LibInt.intR (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) LibInt.intR) X z

/-- **#{x³ + y³ = 1} = 6 + 9 M.** -/
theorem fc_eq (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    (Fc n).1 = 6 + 9 * sumK LibInt.intR (fun a => Q3 n w a * Q3 n w (om1 n a)) (LL n) := by
  have e0 : (Fc n).1 = sumK LibInt.intR (fun a => (delta LibInt.intR a (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w a) * (delta LibInt.intR (om1 n a) (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w (om1 n a))) (LL n) := by
    rw [Fc_sum n hpr w hw1 hw3, sum_fst]
    exact sumK_ext LibInt.intR _ _ (fun a => by
      rw [g3_val n hpr w hw1 hw3 a, g3_val n hpr w hw1 hw3 (om1 n a)]
      show (delta LibInt.intR a (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w a) * (delta LibInt.intR (om1 n a) (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w (om1 n a)) + -(0 * 0) = _; lib_int) _
  have om0 : om1 n (ring (6 * n + 5 + 1)).zero = (ring (6 * n + 5 + 1)).one := by unfold om1; lib_ring
  have om1' : om1 n (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).zero := by unfold om1; lib_ring
  have hd1 : ∀ a, delta LibInt.intR (om1 n a) (ring (6 * n + 5 + 1)).zero = delta LibInt.intR a (ring (6 * n + 5 + 1)).one := fun a => by
    unfold delta
    by_cases h1 : a = (ring (6 * n + 5 + 1)).one
    · rw [ite_pos' _ _ h1, ite_pos' _ _ (by rw [h1]; exact om1')]
    · rw [ite_neg' _ _ h1, ite_neg' _ _ (fun e => h1 (by rw [← CubicDup.om1_om1 n a, e]; exact om0))]
  have hdd : ∀ a, delta LibInt.intR a (ring (6 * n + 5 + 1)).zero * delta LibInt.intR a (ring (6 * n + 5 + 1)).one = 0 := fun a => by
    unfold delta
    by_cases h0 : a = (ring (6 * n + 5 + 1)).zero
    · rw [ite_pos' _ _ h0, ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (6 * n + 5) (h0 ▸ e).symm)]; rfl
    · rw [ite_neg' _ _ h0]; show 0 * _ = 0; lib_int
  have ex : ∀ a, (delta LibInt.intR a (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w a) * (delta LibInt.intR (om1 n a) (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w (om1 n a))
      = delta LibInt.intR a (ring (6 * n + 5 + 1)).zero * delta LibInt.intR a (ring (6 * n + 5 + 1)).one + 3 * (delta LibInt.intR a (ring (6 * n + 5 + 1)).zero * Q3 n w (om1 n a)) + 3 * (delta LibInt.intR a (ring (6 * n + 5 + 1)).one * Q3 n w a)
        + 9 * (Q3 n w a * Q3 n w (om1 n a)) := fun a => by rw [hd1]; lib_int
  have Q1 : Q3 n w (ring (6 * n + 5 + 1)).one = 1 := by
    unfold Q3; rw [ite_pos' _ _ (by
      have := val_of n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 2) (CubicChar.pw_one'' (ring (6 * n + 5 + 1)) _)
      exact this)]
  rw [sumK_ext LibInt.intR _ _ ex, QuartPrimary.sI_add, QuartPrimary.sI_add, QuartPrimary.sI_add, QuartPrimary.sI_mul, QuartPrimary.sI_mul, QuartPrimary.sI_mul,
    sumK_ext LibInt.intR _ _ hdd, show sumK LibInt.intR (fun _ => (0 : Int)) (LL n) = 0 from HeckePrime.zsumR LibInt.intR (LL n), sum_dX n (fun a => Q3 n w (om1 n a)), sum_dX n (Q3 n w), om0, Q1] at e0
  rw [e0]; lib_int

/-- **Gauss's cyclotomic number (0, 0) of order 3**: 9·#{a : a, 1 − a nonzero cubes} = p − 8 + (2a − b), J = a + bω. -/
theorem cyclo00_3 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    9 * sumK LibInt.intR (fun a => Q3 n w a * Q3 n w (om1 n a)) (LL n) = Int.ofNat (6 * n + 5 + 1 + 1) - 8 + (2 * (J n w).1 - (J n w).2) := by
  have e1 := fc_eq n hpr w hw1 hw3
  have e2 := (fermat_hasse n hpr w hw1 hw3).1
  rw [e1] at e2
  calc _ = (6 + 9 * sumK LibInt.intR (fun a => Q3 n w a * Q3 n w (om1 n a)) (LL n)) - 6 := by lib_int
    _ = _ := by rw [e2]; lib_int

/-! ## all nine cyclotomic numbers of order 3 -/

def Iv (w : Zp (6 * n + 5 + 1)) (v : Int × Int) (x : Zp (6 * n + 5 + 1)) : Int := if chi3 n w x = v then 1 else 0

def E (w : Zp (6 * n + 5 + 1)) (v : Int × Int) (x : Zp (6 * n + 5 + 1)) : Int × Int := (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) (chi3 n w x))) ((Cyclo3.cyc3 LibInt.intR).mul v (cb n w x))

def CR (v : Int × Int) : Prop := v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, -1)

theorem E_val (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (v : Int × Int) (hv : CR v) (x : Zp (6 * n + 5 + 1)) : E n w v x = (3 * Iv n w v x + delta LibInt.intR x (ring (6 * n + 5 + 1)).zero, 0) := by
  unfold E Iv
  rw [CubicSextic.cb_cconj n hpr w hw1 hw3]
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx, chi3_zero]; unfold delta; rw [ite_pos' _ _ rfl]
    rcases hv with e | e | e <;> rw [e] <;> rfl
  · unfold delta; rw [ite_neg' _ _ hx]
    rcases CubicFive.chi_cases n w x with e | e | e | e
    · exfalso
      unfold chi3 at e; rw [ite_neg' _ _ hx] at e
      by_cases c1 : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = (ring (6 * n + 5 + 1)).one
      · rw [ite_pos' _ _ c1] at e; exact Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e))
      · rw [ite_neg' _ _ c1] at e
        by_cases c2 : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = w
        · rw [ite_pos' _ _ c2] at e; exact Nat.noConfusion (Int.ofNat.inj (congrArg Prod.snd e))
        · rw [ite_neg' _ _ c2] at e; exact Int.noConfusion (congrArg Prod.fst e)
    all_goals (rw [e]; rcases hv with f | f | f <;> rw [f] <;> rfl)

theorem pair_sum {A : Type} (g : A → Int) : ∀ l : List A, sumK (Cyclo3.cyc3 LibInt.intR) (fun x => (g x, (0 : Int))) l = (sumK LibInt.intR g l, 0)
  | [] => rfl
  | a :: as => by show (Cyclo3.cyc3 LibInt.intR).add (g a, 0) (sumK (Cyclo3.cyc3 LibInt.intR) (fun x => (g x, (0 : Int))) as) = _; rw [pair_sum g as]; exact Prod.ext rfl (show (0 : Int) + 0 = 0 from rfl)

theorem sC_neg (f : Zp (6 * n + 5 + 1) → Int × Int) : ∀ l : List (Zp (6 * n + 5 + 1)), sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).neg (f a)) l = (Cyclo3.cyc3 LibInt.intR).neg (sumK (Cyclo3.cyc3 LibInt.intR) f l)
  | [] => by show (Cyclo3.cyc3 LibInt.intR).zero = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).zero; lib_ring
  | a :: as => by show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg (f a)) (sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).neg (f a)) as) = (Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (f a) (sumK (Cyclo3.cyc3 LibInt.intR) f as)); rw [sC_neg f as]; lib_ring

theorem SAB (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    rw [← JacobiSum.shift1 n (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a)))]
    rw [← D_ne n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (PowerSum.one_ne_zero' _)]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => by
      show (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)) (cb n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)))) = _
      rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)) = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg y) by lib_ring, neg_b n hpr w hw1 hw3]) _

theorem SBA (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    rw [← refl1 n (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a))), ← SAB n hpr w hw1 hw3]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by
      show (Cyclo3.cyc3 LibInt.intR).mul (cb n w (om1 n a)) (chi3 n w (om1 n (om1 n a))) = _
      rw [show om1 n (om1 n a) = a by unfold om1; lib_ring, (Cyclo3.cyc3 LibInt.intR).mul_comm]) _

theorem SBB (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a))) (LL n) = cconj (J n w) := by
    rw [← J2_conj n hpr w hw1 hw3]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [(cb_eq n hpr w hw1 hw3 a).1, (cb_eq n hpr w hw1 hw3 _).1]; rfl) _

/-- **Gauss's cyclotomic numbers of order 3**: for cube roots of unity v, u,
    9·#{a : χ(a) = v, χ(1 − a) = u} = p + v̄ū J + vu J̄ − v̄u − vū − (1 + v̄ + v) − (1 + ū + u). -/
theorem cyclo_vu (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (v u : Int × Int) (hv : CR v) (hu : CR u) :
    (9 * sumK LibInt.intR (fun a => Iv n w v a * Iv n w u (om1 n a)) (LL n), (0 : Int)) =
      (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) (cconj u)) (J n w)))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v u) (cconj (J n w)))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) u) ((Cyclo3.cyc3 LibInt.intR).mul v (cconj u)))))
        ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (cconj v)) v))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (cconj u)) u)) := by
  have om0 : om1 n (ring (6 * n + 5 + 1)).zero = (ring (6 * n + 5 + 1)).one := by unfold om1; lib_ring
  have om1' : om1 n (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).zero := by unfold om1; lib_ring
  -- left side as a sum of (E − δ)(E' − δ')
  have hL : (9 * sumK LibInt.intR (fun a => Iv n w v a * Iv n w u (om1 n a)) (LL n), (0 : Int))
      = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (E n w v a) ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero))) ((Cyclo3.cyc3 LibInt.intR).add (E n w u (om1 n a)) ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one)))) (LL n) := by
    rw [← QuartPrimary.sI_mul, ← pair_sum]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by
      rw [E_val n hpr w hw1 hw3 v hv, E_val n hpr w hw1 hw3 u hu]
      have d1 : delta LibInt.intR (om1 n a) (ring (6 * n + 5 + 1)).zero = delta LibInt.intR a (ring (6 * n + 5 + 1)).one := by
        unfold delta
        by_cases h1 : a = (ring (6 * n + 5 + 1)).one
        · rw [ite_pos' _ _ h1, ite_pos' _ _ (by rw [h1]; exact om1')]
        · rw [ite_neg' _ _ h1, ite_neg' _ _ (fun e => h1 (by rw [← CubicDup.om1_om1 n a, e]; exact om0))]
      rw [d1]
      have dC : ∀ z : Zp (6 * n + 5 + 1), delta (Cyclo3.cyc3 LibInt.intR) a z = (delta LibInt.intR a z, 0) := fun z => by
        unfold delta; by_cases hz : a = z
        · rw [ite_pos' _ _ hz, ite_pos' _ _ hz]; rfl
        · rw [ite_neg' _ _ hz, ite_neg' _ _ hz]; rfl
      rw [dC, dC]
      apply Prod.ext
      · show 9 * (Iv n w v a * Iv n w u (om1 n a)) = (3 * Iv n w v a + delta LibInt.intR a (ring (6 * n + 5 + 1)).zero + -delta LibInt.intR a (ring (6 * n + 5 + 1)).zero) * (3 * Iv n w u (om1 n a) + delta LibInt.intR a (ring (6 * n + 5 + 1)).one + -delta LibInt.intR a (ring (6 * n + 5 + 1)).one) + -((0 + -0) * (0 + -0))
        lib_int
      · show (0 : Int) = (3 * Iv n w v a + delta LibInt.intR a (ring (6 * n + 5 + 1)).zero + -delta LibInt.intR a (ring (6 * n + 5 + 1)).zero) * (0 + -0) + (0 + -0) * (3 * Iv n w u (om1 n a) + delta LibInt.intR a (ring (6 * n + 5 + 1)).one + -delta LibInt.intR a (ring (6 * n + 5 + 1)).one) + -((0 + -0) * (0 + -0))
        lib_int) _
  rw [hL]
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (E n w v a) ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero))) ((Cyclo3.cyc3 LibInt.intR).add (E n w u (om1 n a)) ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one)))
      = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one
          ((Cyclo3.cyc3 LibInt.intR).mul (cconj u) (chi3 n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).mul u (cb n w (om1 n a))))
          ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) (chi3 n w a))) ((Cyclo3.cyc3 LibInt.intR).mul v (cb n w a)))
          ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) (cconj u)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a)))))
          ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v u) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a)))))
          ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) u) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v (cconj u)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a))))))
        ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) (E n w u (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) (E n w v a))))
          ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one))) := fun a => by unfold E; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp]
  repeat rw [sumK_add]
  have hp : ∀ (c : Int × Int) (f : Zp (6 * n + 5 + 1) → Int × Int), sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul c (f a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul c (sumK (Cyclo3.cyc3 LibInt.intR) f (LL n)) := fun c f => (mul_sumK (Cyclo3.cyc3 LibInt.intR) c f (LL n)).symm
  have hcomp : Complete (Cyclo3.cyc3 LibInt.intR) (LL n) := CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  have c1 : chi3 n w (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 LibInt.intR).one := val_of n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 2) (CubicChar.pw_one'' (ring (6 * n + 5 + 1)) _)
  have cb1 : cb n w (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 LibInt.intR).one := by rw [CubicSextic.cb_cconj n hpr w hw1 hw3, c1]; rfl
  have E1 : ∀ x : Int × Int, E n w x (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (cconj x)) x := fun x => by unfold E; rw [c1, cb1]; lib_ring
  have T1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := JacobiSum.sum_one n _
  have T2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cconj u) (chi3 n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by rw [hp, refl1 n (chi3 n w), SA]; lib_ring
  have T3 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul u (cb n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by rw [hp, refl1 n (cb n w), SB]; lib_ring
  have T4 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cconj v) (chi3 n w a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by rw [hp, SA]; lib_ring
  have T5 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul v (cb n w a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by rw [hp, SB]; lib_ring
  have T6 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) (cconj u)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) (cconj u)) (J n w) := by rw [hp]; rfl
  have T7 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v u) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v u) (cconj (J n w)) := by rw [hp, SBB n hpr w hw1 hw3]
  have T8 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) u) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj v) u) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by rw [hp, SAB n hpr w hw1 hw3]
  have T9 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v (cconj u)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul v (cconj u)) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by rw [hp, SBA n hpr w hw1 hw3]
  have T10 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) (E n w u (om1 n a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (E n w u (ring (6 * n + 5 + 1)).one) := by
    rw [sC_neg, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) hcomp (fun a => E n w u (om1 n a)) (ring (6 * n + 5 + 1)).zero, om0]
  have T11 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) (E n w v a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (E n w v (ring (6 * n + 5 + 1)).one) := by
    rw [sC_neg, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) hcomp (E n w v) (ring (6 * n + 5 + 1)).one]
  have T12 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
    rw [FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) hcomp (fun a => delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) (ring (6 * n + 5 + 1)).zero]
    unfold delta; exact ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (6 * n + 5) e.symm)
  rw [T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, E1, E1]
  lib_ring

end CubicCyclo
#print axioms CubicCyclo.g3_val
#print axioms CubicCyclo.Fc_sum
#print axioms CubicCyclo.sum_fst
#print axioms CubicCyclo.sum_dX
#print axioms CubicCyclo.fc_eq
#print axioms CubicCyclo.cyclo00_3
#print axioms CubicCyclo.E_val
#print axioms CubicCyclo.pair_sum
#print axioms CubicCyclo.sC_neg
#print axioms CubicCyclo.SAB
#print axioms CubicCyclo.SBA
#print axioms CubicCyclo.SBB
#print axioms CubicCyclo.cyclo_vu
