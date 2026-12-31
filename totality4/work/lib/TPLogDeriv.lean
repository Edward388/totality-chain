/-
  lib/TPLogDeriv.lean — T46 shared library (G925c): logarithmic derivative of a product in the truncated ring.

    dlt_const_mul   δ(ι(c)·A) = ι(c)·δA
    dlt_prodF       if f_i·g_i = 1 (all i) then δ(Π_{i<n} f_i) = (Π_{i<n} f_i)·Σ_{i<n} δf_i·g_i
    dlt_sum         δ(Σ F) = Σ δF
  (applying δ = q∂_q to the theta product formula gives a closed form for Σ k²cᵏq^{k²}.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPDeriv
import lib.JTPFinite

namespace LibTPLogDeriv
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibTPDeriv LibJTPFinite

variable {R : Type} (K : CRing R) (N : Nat)

theorem dlt_const_mul (c : R) (A : TP R N) :
    dlt K N ((tpR K N).mul (iota K N c) A) = (tpR K N).mul (iota K N c) (dlt K N A) := by
  rw [dlt_mul, dlt_iota]; lib_ring

theorem dlt_zero : dlt K N (tpR K N).zero = (tpR K N).zero :=
  (congrArg (dlt K N) (iota_zero K N).symm).trans (dlt_iota K N K.zero)

theorem dlt_sum {A : Type} (F : A → TP R N) : ∀ l : List A,
    dlt K N (sum (toSemi (tpR K N)) F l) = sum (toSemi (tpR K N)) (fun a => dlt K N (F a)) l
  | [] => dlt_zero K N
  | a :: l => by
    show dlt K N ((tpR K N).add (F a) (sum (toSemi (tpR K N)) F l)) = (tpR K N).add _ _
    rw [dlt_add, dlt_sum F l]

/-- **Logarithmic derivative of a product.** -/
theorem dlt_prodF (f g : Nat → TP R N) (hfg : ∀ i, (tpR K N).mul (f i) (g i) = (tpR K N).one) : ∀ n,
    dlt K N (prodF (tpR K N) f n)
      = (tpR K N).mul (prodF (tpR K N) f n) (sum (toSemi (tpR K N)) (fun i => (tpR K N).mul (dlt K N (f i)) (g i)) (rng n))
  | 0 => by
    show dlt K N (tpR K N).one = (tpR K N).mul (tpR K N).one (tpR K N).zero
    rw [dlt_one]; lib_ring
  | n + 1 => by
    show dlt K N ((tpR K N).mul (prodF (tpR K N) f n) (f n)) = (tpR K N).mul ((tpR K N).mul (prodF (tpR K N) f n) (f n)) _
    rw [dlt_mul, dlt_prodF f g hfg n, sum_rng_succ]
    show _ = (tpR K N).mul ((tpR K N).mul (prodF (tpR K N) f n) (f n))
      ((tpR K N).add (sum (toSemi (tpR K N)) (fun i => (tpR K N).mul (dlt K N (f i)) (g i)) (rng n)) ((tpR K N).mul (dlt K N (f n)) (g n)))
    have h := hfg n
    generalize prodF (tpR K N) f n = P at *
    generalize sum (toSemi (tpR K N)) (fun i => (tpR K N).mul (dlt K N (f i)) (g i)) (rng n) = S
    generalize dlt K N (f n) = df
    generalize f n = fn at h ⊢
    generalize g n = gn at h ⊢
    have e : (tpR K N).mul ((tpR K N).mul P fn) ((tpR K N).add S ((tpR K N).mul df gn))
        = (tpR K N).add ((tpR K N).mul ((tpR K N).mul P S) fn) ((tpR K N).mul ((tpR K N).mul P df) ((tpR K N).mul fn gn)) := by lib_ring
    rw [e, h]; lib_ring

end LibTPLogDeriv

#print axioms LibTPLogDeriv.dlt_const_mul
#print axioms LibTPLogDeriv.dlt_sum
#print axioms LibTPLogDeriv.dlt_prodF

#print axioms LibTPLogDeriv.dlt_zero
