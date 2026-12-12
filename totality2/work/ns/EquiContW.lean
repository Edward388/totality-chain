/-
  ns/EquiContW.lean — T37 cycle 1137 (goal G744): weighted (H¹-level) equicontinuity of the implicit-viscosity
  scheme, over an ordered ring. For weights μ_r, V_r ≥ 0:
    lip_nW      Σ_r μ_r|a_{n,r} − a_{0,r}|² ≤ n·Σ_{j<n} Σ_r μ_r|a_{j+1,r} − a_{j,r}|²
    equicontW   if Σ V|N_t|² ≤ G and Σ V w²|a_t|² ≤ B for all t, then
                Σ_r V_r|a_{t+n,r} − a_{t,r}|² ≤ n·n·(2h²·G + 2h²ν²·B)
  With V = w: Lipschitz in time in the enstrophy norm, G from ForceH2 and B from EnstH2 (truncation-uniform).

  Lean 4 core plus ns/TimeLipN (mode_lipN, lsum_sumN), ns/TimeLipW, ns/EquiCont (sumN_const_le).
-/
import ns.TimeLipW
import ns.EquiCont
import ns.WCS

namespace EquiContW
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin EnstStep EnstDiff TimeLipN TimeLipW

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem lip_nW (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (a : Nat → I → V3 R) (n : Nat) :
    Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (sub3 K (a n r) (a 0 r)) (sub3 K (a n r) (a 0 r)))) l)
      (K.mul (castN K n) (sumN K (fun j => lsum K (fun r => K.mul (μ r) (dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r)))) l) n)) := by
  have t := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (μ r) _ _ (hμ r) (mode_lipN K O.toCone (fun j => a j r) n)) l
  refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
  rw [add_zero']
  have e1 : lsum K (fun r => K.mul (μ r) (K.mul (castN K n) (sumN K (fun j => dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r))) n))) l
      = K.mul (castN K n) (lsum K (fun r => sumN K (fun j => K.mul (μ r) (dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r)))) n) l) := by
    rw [← lsum_mul_left]
    refine lsum_ext K _ _ (fun r => ?_) l
    show K.mul (μ r) (K.mul (castN K n) (sumN K (fun j => dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r))) n)) = _
    rw [← WCS.sumN_mul_l K (μ r)]
    generalize sumN K (fun j => dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r))) n = S
    lib_ring
  rw [e1, lsum_sumN K (fun r j => K.mul (μ r) (dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r)))) l n]

theorem equicontW (l : List I) (kz : I → Mode) (h ν G B : R) (hh : O.nn h) (hν : O.nn ν) (V : I → R) (hV : ∀ r, O.nn (V r))
    (a N : Nat → I → V3 R) (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hG : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (V r) (dot3 K (N t r) (N t r))) l) G)
    (hB : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (K.mul (V r) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a t r) (a t r))) l) B)
    (t n : Nat) :
    Le K O.toCone (lsum K (fun r => K.mul (V r) (dot3 K (sub3 K (a (t + n) r) (a t r)) (sub3 K (a (t + n) r) (a t r)))) l)
      (K.mul (castN K n) (K.mul (castN K n)
        (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) G) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν))) B)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have step : ∀ j, Le K O.toCone
      (lsum K (fun r => K.mul (V r) (dot3 K (sub3 K (a (t + j + 1) r) (a (t + j) r)) (sub3 K (a (t + j + 1) r) (a (t + j) r)))) l)
      (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) G) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν))) B)) := by
    intro j
    have tl := time_lipW K O.toCone l h ν hh hν (wt K kz) V hw hV (a (t + j + 1)) (a (t + j)) (N (t + j)) (hs (t + j))
    exact le_trans' K O.toCone _ _ _ tl (le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq h)) (hG (t + j)))
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq h) (O.nn_sq ν))) (hB (t + j))))
  have ln := lip_nW K O l V hV (fun j => a (t + j)) n
  have sc := EquiCont.sumN_const_le K O _ _ step n
  have m := le_mul_nn K O.toCone (castN K n) _ _ (RatModel.nn_cast K O.toCone n) sc
  exact le_trans' K O.toCone _ _ _ ln m

end Gen

end EquiContW

#print axioms EquiContW.lip_nW
#print axioms EquiContW.equicontW
