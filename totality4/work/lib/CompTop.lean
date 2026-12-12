/-
  lib/CompTop.lean — T46 shared library: degree bound and leading coefficient of a product and of a
  composition, coefficientwise, over any commutative ring. `VB K p d` says every coefficient of p above
  index d vanishes (deg p ≤ d, trailing zeros allowed).
    mul_vb, mul_top   VB p a, VB q b ⇒ VB (p q) (a + b), [x^(a+b)](p q) = p_a q_b
    comp_vb_top       VB q (n'+1), VB f m ⇒ VB (f ∘ q) (m (n'+1)), [x^(m(n'+1))](f ∘ q) = f_m (q_(n'+1))^m
    demo_ct           (x^2 + 1) ∘ (2x + 3): top coefficient 4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CompLaws
import lib.MonicDeg

namespace LibCompTop
open DetChain LibRing LibSum LibSemi LibPoly LibSylvRes LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws

variable {R : Type} (K : CRing R)

/-- Every coefficient above index d vanishes. -/
def VB (p : List R) (d : Nat) : Prop := ∀ k, d < k → cf K p k = K.zero

theorem lt_sub_of (b i u e : Nat) : b < i + u + b + 1 + e - i := by
  rw [show i + u + b + 1 + e = i + (u + b + 1 + e) by lib_nat, add_sub_left']
  exact Nat.le.intro (show b + 1 + (u + e) = u + b + 1 + e by lib_nat)

theorem mul_vb (p q : List R) (a b : Nat) (hp : VB K p a) (hq : VB K q b) : VB K (mulP K p q) (a + b) := by
  intro k hk
  rw [cf_mulP]
  refine LibResMulB.sum_none K _ (k + 1) (fun i _ => ?_)
  rcases Nat.lt_or_ge a i with h | h
  · show K.mul (cf K p i) _ = _
    rw [hp i h]; try lib_ring
  · obtain ⟨u, hu⟩ := Nat.le.dest h
    obtain ⟨e, he⟩ := Nat.le.dest hk
    have hk' : k = i + u + b + 1 + e := by rw [← he, ← hu]
    show K.mul _ (cf K q (k - i)) = _
    rw [hk', hq _ (lt_sub_of b i u e)]; lib_ring

theorem mul_top (p q : List R) (a b : Nat) (hp : VB K p a) (hq : VB K q b) :
    cf K (mulP K p q) (a + b) = K.mul (cf K p a) (cf K q b) := by
  rw [cf_mulP, show a + b + 1 = a + (b + 1) by lib_nat, sum_rng_add, LibResMulB.sum_first]
  have h1 : sum (toSemi K) (fun i => K.mul (cf K p i) (cf K q (a + b - i))) (rng a) = K.zero :=
    LibResMulB.sum_none K _ a (fun j hj => by
      obtain ⟨u, hu⟩ := Nat.le.dest hj
      have ha : a + b = j + u + b + 1 + 0 := by rw [← hu]; lib_nat
      show K.mul _ (cf K q (a + b - j)) = _
      rw [ha, hq _ (lt_sub_of b j u 0)]; lib_ring)
  have h3 : sum (toSemi K) (fun j => K.mul (cf K p (a + (j + 1))) (cf K q (a + b - (a + (j + 1))))) (rng b) = K.zero :=
    LibResMulB.sum_none K _ b (fun j _ => by
      show K.mul (cf K p (a + (j + 1))) _ = _
      rw [hp _ (Nat.le.intro (show a + 1 + j = a + (j + 1) by lib_nat))]; lib_ring)
  rw [h1, h3]
  show K.add K.zero (K.add (K.mul (cf K p a) (cf K q (a + b - a))) K.zero) = _
  rw [add_sub_left']; lib_ring

theorem cf_single_succ (c : R) (k : Nat) : cf K [c] (k + 1) = K.zero := rfl

/-- **Leading coefficient of a composition.** -/
theorem comp_vb_top (q : List R) (n' : Nat) (hq : VB K q (n' + 1)) :
    ∀ (f : List R) (m : Nat), VB K f m →
      And (VB K (compP K q f) (m * (n' + 1))) (cf K (compP K q f) (m * (n' + 1)) = K.mul (cf K f m) (pw K (cf K q (n' + 1)) m))
  | [], m, _ => ⟨fun _ _ => rfl, by show K.zero = K.mul K.zero _; lib_ring⟩
  | c :: p, 0, hf => by
    have hp0 : CEq K p [] := fun k => hf (k + 1) (Nat.succ_pos k)
    have hz : CEq K (compP K q p) [] := compP_zero K q p hp0
    have hcf : ∀ k, cf K (compP K q (c :: p)) k = cf K [c] k := fun k => by
      rw [cf_compP_cons, cf_mulP_zero_r K q _ hz]; lib_ring
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨e, he⟩ := Nat.le.dest hk
      rw [hcf, ← he, show Nat.succ (0 * (n' + 1)) + e = e + 1 by lib_nat]; rfl
    · rw [show 0 * (n' + 1) = 0 by lib_nat, hcf]
      show c = K.mul c K.one; lib_ring
  | c :: p, m' + 1, hf => by
    have hp : VB K p m' := fun k hk => hf (k + 1) (Nat.succ_lt_succ hk)
    have ih := comp_vb_top q n' hq p m' hp
    have hidx : (m' + 1) * (n' + 1) = n' + 1 + m' * (n' + 1) := by lib_nat
    have hidx1 : (m' + 1) * (n' + 1) = (m' * (n' + 1) + n') + 1 := by lib_nat
    have vbm := mul_vb K q (compP K q p) (n' + 1) (m' * (n' + 1)) hq ih.1
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨e, he⟩ := Nat.le.dest hk
      have hk' : k = (m' * (n' + 1) + n' + 1 + e) + 1 := by
        rw [← he, hidx1]; show m' * (n' + 1) + n' + 1 + 1 + e = _
        exact Nat.succ_add _ e
      rw [cf_compP_cons, vbm k (by rw [← hidx]; exact hk), hk', cf_single_succ]; lib_ring
    · rw [cf_compP_cons, hidx, mul_top K q (compP K q p) _ _ hq ih.1, ih.2, ← hidx, hidx1, cf_single_succ]
      show K.add K.zero (K.mul (cf K q (n' + 1)) (K.mul (cf K p m') (pw K (cf K q (n' + 1)) m')))
        = K.mul (cf K p m') (K.mul (pw K (cf K q (n' + 1)) m') (cf K q (n' + 1)))
      lib_ring

theorem demo_ct : cf LibInt.intR (compP LibInt.intR [3, 2] [1, 0, 1]) 2 = 4 := by decide

end LibCompTop

#print axioms LibCompTop.lt_sub_of
#print axioms LibCompTop.mul_vb
#print axioms LibCompTop.mul_top
#print axioms LibCompTop.cf_single_succ
#print axioms LibCompTop.comp_vb_top
#print axioms LibCompTop.demo_ct
