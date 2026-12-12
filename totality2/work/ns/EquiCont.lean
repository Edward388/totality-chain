/-
  ns/EquiCont.lean — T37 cycle 1081 (goal G656c): truncation-uniform equicontinuity of the implicit-viscosity
  Fourier–Galerkin scheme, over an ordered field. If on the time interval Z(a_t) ≤ Zb and A(a_t) ≤ Aa (EnstLocalTime),
  and the force satisfies Σ|N_t|² ≤ Σ|Nl(a_t,a_t)|² (e.g. Leray-projected), then for every t, n:
    equicont   Σ_r |a_{t+n,r} − a_{t,r}|² ≤ n·n·(2h²·Aa·(135ι²·Zb + ν²)),
  i.e. |a(t + nh) − a(t)|_{L²} ≤ (nh)·sqrt(2Aa(135ι²Zb + ν²)): Lipschitz in time with a constant independent of the
  number of modes (TimeLip + ForceUniform + TimeLipN).

  Lean 4 core plus ns/TimeLipN, ns/TimeLip, ns/ForceUniform, ns/NormCompare, ns/EnstGalerkin.
-/
import ns.TimeLipN
import ns.TimeLip
import ns.EnstGalerkin
import ns.TruncRate

namespace EquiCont
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstDiff TimeLip TimeLipN

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem sumN_const_le (f : Nat → R) (C : R) (h : ∀ j, Le K O.toCone (f j) C) : ∀ n,
    Le K O.toCone (sumN K f n) (K.mul (castN K n) C)
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero C; lib_ring⟩
  | n + 1 => by
    have ih := sumN_const_le f C h n
    have s := le_add' K O.toCone _ _ _ _ ih (h n)
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul (castN K n) C) C) K.zero = K.mul (K.add K.one (castN K n)) C
    lib_ring

include mul_inv h10 in
theorem equicont (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Zb Aa : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hZ : ∀ t, Le K O.toCone (Zs K l kz a t) Zb) (hA : ∀ t, Le K O.toCone (As K l kz a t) Aa) (t n : Nat) :
    Le K O.toCone (lsum K (fun r => dot3 K (sub3 K (a (t + n) r) (a t r)) (sub3 K (a (t + n) r) (a t r))) l)
      (K.mul (castN K n) (K.mul (castN K n)
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul Aa (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  -- one step bound
  have step : ∀ j, Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (a (t + j + 1) r) (a (t + j) r)) (sub3 K (a (t + j + 1) r) (a (t + j) r))) l)
      (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul Aa (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)))) := by
    intro j
    have tl := time_lip K O.toCone l h ν hh hν (wt K kz) hw (a (t + j + 1)) (a (t + j)) (N (t + j)) (hs (t + j))
    have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a (t + j)) (a (t + j))
    have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone (a (t + j) p))) l
    -- Σ|N|² ≤ ι²·A·(135·Z) ≤ 135 ι² Aa Zb
    have b1 := le_trans' K O.toCone _ _ _ (hN (t + j)) fu
    have nA : O.nn (As K l kz a (t + j)) := lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
    have nZ : O.nn (Zs K l kz a (t + j)) := lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l
    have b2 : Le K O.toCone (lsum K (fun r => dot3 K (N (t + j) r) (N (t + j) r)) l)
        (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) Zb))) := by
      refine le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) ?_)
      exact TruncRate.mm K O _ _ _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hZb) (le_trans' K O.toCone _ _ _ hH (hA (t + j)))
        (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone 135) (hZ (t + j)))
    have s1 := le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq h)) b2)
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq h) (O.nn_sq ν))) (hA (t + j)))
    refine le_trans' K O.toCone _ _ _ tl (le_trans' K O.toCone _ _ _ s1 ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add _ _) K.zero = _
    lib_ring
  have ln := lip_n K O.toCone l (fun j => a (t + j)) n
  have sc := sumN_const_le K O _ _ step n
  have m := le_mul_nn K O.toCone (castN K n) _ _ (RatModel.nn_cast K O.toCone n) sc
  exact le_trans' K O.toCone _ _ _ ln m

end Gen

end EquiCont

#print axioms EquiCont.sumN_const_le
#print axioms EquiCont.equicont
