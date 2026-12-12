/-
  ns/ChooseCutoff.lean — T37 cycle 1005 (goal G655): the cutoffs of the large-data local bound exist. Over an ordered
  field with inverses that is Archimedean (every element is below some castN n; ℚ is), for every level Zb ≥ 0,
  coupling ι and viscosity ν ≠ 0 there are R, t₀ ∈ ℕ with
    c₂(R, t₀) · Zb ≤ ν²,   c₂ = 2ι²((2R+1)³/(t₀+1)² + 135/(R+1))
  (choose_cutoff), so EnstLocalGalerkin.local_galerkin applies to arbitrary data with constants fixed by Zb alone.
  Step lemma (small_inv): if X ≤ castN(n+1) then X·(n+1)^{−1} ≤ 1.

  Lean 4 core plus ns/EnstLocalGalerkin (C2, cc), ns/LatticeSum (iv), ns/EnstGlobal (le_of_mul_le).
-/
import ns.EnstLocalGalerkin

namespace ChooseCutoff
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal LatticeSum EnstLocalGalerkin ForceTwoScale
  GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem small_inv (X : R) (n : Nat) (h : Le K O.toCone X (castN K (n + 1))) :
    Le K O.toCone (K.mul X (iv K inv (n + 1))) K.one := by
  have m := ForceSob.le_mul_right' K O.toCone h (iv_nn K O inv mul_inv h10 n)
  rw [iv_mul K O inv mul_inv h10 n] at m
  exact m

include O in
theorem two_ne (h1 : K.one ≠ K.zero) : K.add K.one K.one ≠ K.zero := by
  intro e
  have n1 : O.nn K.one := RatModel.nn_one' K O.toCone
  have l1 : Le K O.toCone K.one K.zero := ⟨K.one, n1, e⟩
  have l2 : Le K O.toCone K.zero K.one := ⟨K.one, n1, by lib_ring⟩
  exact h1 (O.antisym _ _ l1 l2)

/-- if c·(Y·ν⁻²)·x ≤ 1-type bound: from X·iv ≤ 1 with X = W·iν·iν, get W·iv ≤ ν² -/
theorem scale_back (W ν iν v : R) (hν : K.mul ν iν = K.one) (hW : Le K O.toCone (K.mul (K.mul W (K.mul iν iν)) v) K.one) :
    Le K O.toCone (K.mul W v) (K.mul ν ν) := by
  have m := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) hW
  have e : K.mul (K.mul ν ν) (K.mul (K.mul W (K.mul iν iν)) v) = K.mul (K.mul W v) (K.mul (K.mul ν iν) (K.mul ν iν)) := by
    lib_ring
  rw [e, hν] at m
  have e2 : K.mul (K.mul W v) (K.mul K.one K.one) = K.mul W v := by lib_ring
  have e3 : K.mul (K.mul ν ν) K.one = K.mul ν ν := by lib_ring
  rw [e2, e3] at m
  exact m

include mul_inv h10 in
theorem choose_cutoff (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n))
    (ι ν Zb : R) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb) :
    ∃ Rc t0 : Nat, Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν) := by
  have hν := mul_inv ν hν0
  generalize inv ν = iν at hν
  -- 4ι²·135·Zb·ν⁻² ≤ R + 1
  have ⟨n1, hn1⟩ := arch (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K 135) Zb)) (K.mul iν iν))
  -- n1 ≤ n1 + 1 as casts
  have hR : Le K O.toCone (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K 135) Zb)) (K.mul iν iν)) (castN K (n1 + 1)) :=
    le_trans' K O.toCone _ _ _ hn1 (RatModel.cast_mono K O.toCone n1 (n1 + 1) (Nat.le_succ n1))
  have bR := scale_back K O _ ν iν _ hν (by
    have := small_inv K O inv mul_inv h10 _ n1 hR
    have e : K.mul (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K 135) Zb)) (K.mul iν iν)) (iv K inv (n1 + 1))
        = K.mul (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K 135) Zb)) (K.mul iν iν)) (iv K inv (n1 + 1)) := rfl
    exact this)
  -- 4ι²·cube(R)·Zb·ν⁻² ≤ t₀ + 1
  have ⟨n2, hn2⟩ := arch (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K (cube n1)) Zb)) (K.mul iν iν))
  have hT : Le K O.toCone (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K (cube n1)) Zb)) (K.mul iν iν)) (castN K (n2 + 1)) :=
    le_trans' K O.toCone _ _ _ hn2 (RatModel.cast_mono K O.toCone n2 (n2 + 1) (Nat.le_succ n2))
  have bT := scale_back K O _ ν iν _ hν (small_inv K O inv mul_inv h10 _ n2 hT)
  refine ⟨n1, n2, ?_⟩
  -- iT² ≤ iT since iT ≤ 1
  have iTn := iv_nn K O inv mul_inv h10 n2
  have iT1 : Le K O.toCone (iv K inv (n2 + 1)) K.one := by
    have e := iv_mul K O inv mul_inv h10 n2
    refine ⟨K.mul (castN K n2) (iv K inv (n2 + 1)), O.nn_mul _ _ (RatModel.nn_cast K O.toCone n2) iTn, ?_⟩
    rw [← e]; show _ = K.mul (K.add K.one (castN K n2)) _; lib_ring
  have iTT := le_mul_nn K O.toCone (iv K inv (n2 + 1)) _ _ iTn iT1
  have e1 : K.mul (iv K inv (n2 + 1)) K.one = iv K inv (n2 + 1) := by lib_ring
  rw [e1] at iTT
  -- the T-term: 2ι²·cube·iT²·Zb ≤ 2ι²·cube·iT·Zb ≤ ν²/2
  have nW : O.nn (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K (cube n1)) Zb)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 4) (O.nn_sq ι)) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hZb)
  have tT := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ nW iTT) bT
  -- sum: 2·(c₂ Zb) ≤ 2 ν²  ⇒  c₂ Zb ≤ ν²
  have s := le_add' K O.toCone _ _ _ _ tT bR
  apply le_of_mul_le K O (K.add K.one K.one) _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
    (two_ne K O h10)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)
  · show K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
        (K.add (K.mul (castN K (cube n1)) (K.mul (inv (castN K (n2 + 1))) (inv (castN K (n2 + 1)))))
          (K.mul (castN K 135) (iv K inv (n1 + 1))))) Zb)) K.zero
      = K.add (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K (cube n1)) Zb))
          (K.mul (iv K inv (n2 + 1)) (iv K inv (n2 + 1))))
        (K.mul (K.mul (K.mul (castN K 4) (K.mul ι ι)) (K.mul (castN K 135) Zb)) (iv K inv (n1 + 1)))
    have c4 : castN K 4 = K.add (K.add K.one K.one) (K.add K.one K.one) := by
      show K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) = _; lib_ring
    rw [c4]; show _ = K.add (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul ι ι))
        (K.mul (castN K (cube n1)) Zb)) (K.mul (inv (castN K (n2 + 1))) (inv (castN K (n2 + 1))))) _
    lib_ring
  · lib_ring

end Gen

end ChooseCutoff

#print axioms ChooseCutoff.small_inv
#print axioms ChooseCutoff.two_ne
#print axioms ChooseCutoff.scale_back
#print axioms ChooseCutoff.choose_cutoff
