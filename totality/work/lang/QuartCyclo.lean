/-
  lang/QuartCyclo — T43, cycle 242: all sixteen cyclotomic numbers of order 4.

  p = 4n + 5, χ quartic, ρ = χ², J = J(χ,χ), K = J(ρ,χ) = χ(−1)J (QuartDup). For fourth roots of unity v, u:
      4[χ(x) = v] + [x = 0] = 1 + v̄χ(x) + v̄²ρ(x) + vχ̄(x)      (E4_val)
      cyclo4_vu   16·#{a : χ(a) = v, χ(1 − a) = u} = p + v̄ūJ + vuJ̄ − v̄²ū² − χ(−1)(v̄u + vū) + (v̄ū² + v̄²ū)K + (vū² + v̄²u)K̄
                                                     − (1 + v̄ + v̄² + v) − (1 + ū + ū² + u)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.FermatQuartic

namespace QuartCyclo

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup FermatQuartic
open LibRing (castZ castN)

variable (n : Nat)

def Iv (ι : Zp (4 * n + 3 + 1)) (v : Int × Int) (x : Zp (4 * n + 3 + 1)) : Int := if chi4 n ι x = v then 1 else 0

def E4 (ι : Zp (4 * n + 3 + 1)) (v : Int × Int) (x : Zp (4 * n + 3 + 1)) : Int × Int :=
  (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (chi4 n ι x))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (rho n ι x))) ((Cyclo4.cyc4 LibInt.intR).mul v (chib n ι x))

def R4 (v : Int × Int) : Prop := v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, 0) ∨ v = (0, -1)

theorem E4_val (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (v : Int × Int) (hv : R4 v) (x : Zp (4 * n + 3 + 1)) :
    E4 n ι v x = (4 * Iv n ι v x + delta LibInt.intR x (ring (4 * n + 3 + 1)).zero, 0) := by
  unfold E4 Iv rho
  rw [chib_eq n hpr ι hi]
  by_cases hx : x = (ring (4 * n + 3 + 1)).zero
  · rw [hx, chi4_zero]; unfold delta; rw [ite_pos' _ _ rfl]
    rcases hv with e | e | e | e <;> rw [e] <;> rfl
  · unfold delta; rw [ite_neg' _ _ hx]
    rcases ResidueCriterion.chi4_cases n ι x with e | e | e | e | e
    · exact absurd e (chi4_ne n hpr ι hi x hx)
    all_goals (rw [e]; rcases hv with f | f | f | f <;> rw [f] <;> rfl)

theorem pair_sum {A : Type} (g : A → Int) : ∀ l : List A, sumK (Cyclo4.cyc4 LibInt.intR) (fun x => (g x, (0 : Int))) l = (sumK LibInt.intR g l, 0)
  | [] => rfl
  | a :: as => by show (Cyclo4.cyc4 LibInt.intR).add (g a, 0) (sumK (Cyclo4.cyc4 LibInt.intR) (fun x => (g x, (0 : Int))) as) = _; rw [pair_sum g as]; exact Prod.ext rfl (show (0 : Int) + 0 = 0 from rfl)

theorem sC_neg (f : Zp (4 * n + 3 + 1) → Int × Int) : ∀ l : List (Zp (4 * n + 3 + 1)), sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).neg (f a)) l = (Cyclo4.cyc4 LibInt.intR).neg (sumK (Cyclo4.cyc4 LibInt.intR) f l)
  | [] => by show (Cyclo4.cyc4 LibInt.intR).zero = (Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).zero; lib_ring
  | a :: as => by show (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).neg (f a)) (sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).neg (f a)) as) = (Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add (f a) (sumK (Cyclo4.cyc4 LibInt.intR) f as)); rw [sC_neg f as]; lib_ring

/-- **Gauss's cyclotomic numbers of order 4.** -/
theorem cyclo4_vu (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (v u : Int × Int) (hv : R4 v) (hu : R4 u) :
    (16 * sumK LibInt.intR (fun a => Iv n ι v a * Iv n ι u (om n a)) (LL n), (0 : Int)) =
      (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0)
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj u)) (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v u) (gconj (Jq n (chi4 n ι)))))
        ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) u) ((Cyclo4.cyc4 LibInt.intR).mul v (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (gconj u))) (J2 n ι)))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul v ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) u)) (gconj (J2 n ι))))
        ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one (gconj v)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v))) v)))
        ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) u)) := by
  have om0 : om n (ring (4 * n + 3 + 1)).zero = (ring (4 * n + 3 + 1)).one := by unfold om; lib_ring
  have om1' : om n (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).zero := by unfold om; lib_ring
  have hL : (16 * sumK LibInt.intR (fun a => Iv n ι v a * Iv n ι u (om n a)) (LL n), (0 : Int))
      = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (E4 n ι v a) ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero))) ((Cyclo4.cyc4 LibInt.intR).add (E4 n ι u (om n a)) ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one)))) (LL n) := by
    rw [← QuartPrimary.sI_mul, ← pair_sum]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by
      rw [E4_val n hpr ι hi v hv, E4_val n hpr ι hi u hu]
      have d1 : delta LibInt.intR (om n a) (ring (4 * n + 3 + 1)).zero = delta LibInt.intR a (ring (4 * n + 3 + 1)).one := by
        unfold delta
        by_cases h1 : a = (ring (4 * n + 3 + 1)).one
        · rw [ite_pos' _ _ h1, ite_pos' _ _ (by rw [h1]; exact om1')]
        · rw [ite_neg' _ _ h1, ite_neg' _ _ (fun e => h1 (by rw [← om_om n a, e]; exact om0))]
      rw [d1]
      have dC : ∀ z : Zp (4 * n + 3 + 1), delta (Cyclo4.cyc4 LibInt.intR) a z = (delta LibInt.intR a z, 0) := fun z => by
        unfold delta; by_cases hz : a = z
        · rw [ite_pos' _ _ hz, ite_pos' _ _ hz]; rfl
        · rw [ite_neg' _ _ hz, ite_neg' _ _ hz]; rfl
      rw [dC, dC]
      apply Prod.ext
      · show 16 * (Iv n ι v a * Iv n ι u (om n a)) = (4 * Iv n ι v a + delta LibInt.intR a (ring (4 * n + 3 + 1)).zero + -delta LibInt.intR a (ring (4 * n + 3 + 1)).zero) * (4 * Iv n ι u (om n a) + delta LibInt.intR a (ring (4 * n + 3 + 1)).one + -delta LibInt.intR a (ring (4 * n + 3 + 1)).one) + -((0 + -0) * (0 + -0))
        lib_int
      · show (0 : Int) = (4 * Iv n ι v a + delta LibInt.intR a (ring (4 * n + 3 + 1)).zero + -delta LibInt.intR a (ring (4 * n + 3 + 1)).zero) * (0 + -0) + (0 + -0) * (4 * Iv n ι u (om n a) + delta LibInt.intR a (ring (4 * n + 3 + 1)).one + -delta LibInt.intR a (ring (4 * n + 3 + 1)).one)
        lib_int) _
  rw [hL]
  -- expand into the sixteen sums and the boundary terms
  have hexp : ∀ a, (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (E4 n ι v a) ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero))) ((Cyclo4.cyc4 LibInt.intR).add (E4 n ι u (om n a)) ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one)))
      = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (chi4 n ι (om n a))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u)) (rho n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul u (chib n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (chi4 n ι a)) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (rho n ι a))) ((Cyclo4.cyc4 LibInt.intR).mul v (chib n ι a))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) u) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a))))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a))))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) u) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a))))))
        ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero) (E4 n ι u (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one) (E4 n ι v a))))
        ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero) (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one)) := fun a => by unfold E4; lib_ring
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hexp]
  repeat rw [sumK_add]
  have hp : ∀ (c : Int × Int) (f : Zp (4 * n + 3 + 1) → Int × Int), sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul c (f a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul c (sumK (Cyclo4.cyc4 LibInt.intR) f (LL n)) := fun c f => (mul_sumK (Cyclo4.cyc4 LibInt.intR) c f (LL n)).symm
  have hcomp : Complete (Cyclo4.cyc4 LibInt.intR) (LL n) := CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)
  have SA : sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chi4_sum n hpr ι hi
  have SR : sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := rho_sum n hpr ι hi
  have SB : sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chib_sum n hpr ι hi
  have c1 : chi4 n ι (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one := chi_one n hpr ι hi
  have r1 : rho n ι (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one := rho_one n hpr ι hi
  have b1 : chib n ι (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one := chib_one n hpr ι hi
  have E1 : ∀ x : Int × Int, E4 n ι x (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one (gconj x)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj x) (gconj x))) x := fun x => by unfold E4; rw [c1, r1, b1]; lib_ring
  have T1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  have Tu1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (gconj u) (chi4 n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by rw [hp, refl_om n (chi4 n ι), SA]; lib_ring
  have Tu2 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u)) (rho n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by rw [hp, refl_om n (rho n ι), SR]; lib_ring
  have Tu3 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul u (chib n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by rw [hp, refl_om n (chib n ι), SB]; lib_ring
  have Tv1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (gconj v) (chi4 n ι a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by rw [hp, SA]; lib_ring
  have Tv2 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (rho n ι a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by rw [hp, SR]; lib_ring
  have Tv3 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul v (chib n ι a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by rw [hp, SB]; lib_ring
  have TAA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj u)) (Jq n (chi4 n ι)) := by rw [hp]; rfl
  have TBB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v u) (gconj (Jq n (chi4 n ι))) := by
    rw [hp, ← Jb_conj n hpr ι hi]; rfl
  have TRR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) := by
    rw [hp, J_rho n hpr ι hi]; lib_ring
  have SAB := FermatQuartic.T13 n hpr ι hi
  have SBA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
    rw [← SAB, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have TAB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) u) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) u) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by rw [hp, SAB]
  have TBA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by rw [hp, SBA]
  have SRA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a))) (LL n) = J2 n ι := rfl
  have SAR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a))) (LL n) = J2 n ι := by
    rw [← SRA, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have SRB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a))) (LL n) = gconj (J2 n ι) := by
    unfold J2; rw [gconj_sum]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [gconj_mul, gconj_rho n hpr ι hi, chib_eq n hpr ι hi]) _
  have SBR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a))) (LL n) = gconj (J2 n ι) := by
    rw [← SRB, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have TAR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) (J2 n ι) := by rw [hp, SAR]
  have TRA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (gconj u)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) (gconj u)) (J2 n ι) := by rw [hp]; rfl
  have TBR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul v ((Cyclo4.cyc4 LibInt.intR).mul (gconj u) (gconj u))) (gconj (J2 n ι)) := by rw [hp, SBR]
  have TRB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) u) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (gconj v) (gconj v)) u) (gconj (J2 n ι)) := by rw [hp, SRB]
  have T10 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero) (E4 n ι u (om n a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).neg (E4 n ι u (ring (4 * n + 3 + 1)).one) := by
    rw [sC_neg, FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) hcomp (fun a => E4 n ι u (om n a)) (ring (4 * n + 3 + 1)).zero, om0]
  have T11 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one) (E4 n ι v a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).neg (E4 n ι v (ring (4 * n + 3 + 1)).one) := by
    rw [sC_neg, FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) hcomp (E4 n ι v) (ring (4 * n + 3 + 1)).one]
  have T12 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero) (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by
    rw [FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) hcomp (fun a => delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one) (ring (4 * n + 3 + 1)).zero]
    unfold delta; exact ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (4 * n + 3) e.symm)
  rw [T1, Tu1, Tu2, Tu3, Tv1, Tv2, Tv3, TAA, TBB, TRR, TAB, TBA, TAR, TRA, TBR, TRB, T10, T11, T12, E1, E1]
  lib_ring

end QuartCyclo
#print axioms QuartCyclo.E4_val
#print axioms QuartCyclo.pair_sum
#print axioms QuartCyclo.sC_neg
#print axioms QuartCyclo.cyclo4_vu
