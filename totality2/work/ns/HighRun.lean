/-
  ns/HighRun.lean — T37 G795-P, lemma P5c-e: the high shells along a CN run, conditional only on the force budget.
  For a run a_{t+1} = CN step of a_t with forces F_t, damped-mode weights V (V_r = 0 or hνw_r ≥ 1), a Young pair
  εη = 1 with 2nε ≤ 1:
      Σ_r V q²|a_n|² ≤ 2·(Σ_r V q²|a_0|² + Σ_{t<n} (1 + η)h²·Σ_r V|F_t|²)
  (CNHighEps.hi_sum_eps at every step, HighRec.rec_two). With V = χν (ν|k|² = 1) the left side is h²ν²·Z_high(a_n);
  the force sum is the H^(-1) budget (ForceHm1Agmon per step) — the open P5c-b.

  Lean 4 core plus ns/HighRec, ns/CNHighEps. Proofs by hand.
-/
import ns.HighRec
import ns.CNHighEps

namespace HighRun
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall FourierGalerkin PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem high_run (h ν ε η : R) (w V : I → R) (a F : Nat → I → V3 R)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r) (F t r))
    (hεη : K.mul ε η = K.one) (hε : O.nn ε) (hη : O.nn η)
    (hV : ∀ r, O.nn (V r)) (hq : ∀ r, V r = K.zero ∨ Le K O.toCone K.one (K.mul h (K.mul ν (w r)))) (l : List I) (n : Nat)
    (hn : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K n) ε)) K.one) :
    Le K O.toCone (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a n r) (a n r)))) l)
      (K.mul (K.add K.one K.one)
        (K.add (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a 0 r) (a 0 r)))) l)
          (HighRec.gsum K (fun t => K.mul (K.mul (K.add K.one η) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (F t r) (F t r))) l)) n))) := by
  have o := RatModel.nn_one' K O.toCone
  have hg : ∀ t, O.nn (K.mul (K.mul (K.add K.one η) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (F t r) (F t r))) l)) :=
    fun t => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ o hη) (O.nn_sq h))
      (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hV r) (d3nn K O.toCone _)) l)
  have hX0 : O.nn (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a 0 r) (a 0 r)))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hV r) (O.nn_mul _ _ (O.nn_sq _) (d3nn K O.toCone _))) l
  exact HighRec.rec_two K O ε
    (fun t => lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a t r) (a t r)))) l)
    (fun t => K.mul (K.mul (K.add K.one η) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (F t r) (F t r))) l))
    hε hg hX0 (fun t => CNHighEps.hi_sum_eps K O.toCone h ν ε η w V (a (t + 1)) (a t) (F t) (st t) hεη hε hV hq l) n hn

end HighRun

#print axioms HighRun.high_run
