/-
  lib/HeckePPr.lean — T46 shared library: the T_p T_n recursion for a prime p = q + 2 and n + 1 with every divisor of
  p (n + 1) prime to p equal to 1 (n + 1 a power of p). For z = (A, B, D) of determinant p (n + 1):
    count_z      #{(x, y) : U_y U_x ≡ U_z} = 1 + Σ_{b < p} [p | A, p | B, p | D]
    hecke_pp     (T_p (T_n f))(ω) = (T_{p(n+1)} f)(ω) + Σ_z [z valid] (Σ_{b<p} [p | A, B, D]) f(U_z ω)
                 for f invariant under the translations T^b (the second sum is p Σ_w f(p U_w ω), w of determinant n/p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPc
import lib.RelSumW
import lib.HeckeLattice

namespace LibHeckePPr
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibHeckeBox LibHeckeSum LibHeckeMul
  LibGamma0 LibHeckePP LibHeckePPc LibHeckeLattice

def allB (q A B D : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (A : Int) && (LibIntDvdB.idvB (q + 2) (B : Int) && LibIntDvdB.idvB (q + 2) (D : Int))

theorem and_false' (c : Bool) : (c && false) = false := by cases c <;> rfl
theorem and_true' (c : Bool) : (c && true) = c := by cases c <;> rfl

section
variable {R : Type} (K : CSemi R)

theorem rel_vx (q n' N' : Nat) (x y z : Tri) (h : validB (q + 1) x = false) :
    prodRel (q + 1) n' N' (x, y) z = false := by
  unfold prodRel; rw [h]; rfl

theorem inner_vx (q n' N' : Nat) (z : Tri) (x : Tri) :
    sum K (fun y => indK K (prodRel (q + 1) n' N' (x, y) z)) (box (n' + 2))
      = K.mul (indK K (validB (q + 1) x)) (sum K (fun y => indK K (prodRel (q + 1) n' N' (x, y) z)) (box (n' + 2))) := by
  cases hv : validB (q + 1) x with
  | true => exact (K.one_mul _).symm
  | false =>
    rw [sum_ext K _ (fun _ => K.zero) (fun y => by rw [rel_vx q n' N' x y z hv]; rfl), sum_zero]
    exact (K.zero_mul _).symm

/-- b − B is divisible by p exactly for b = B mod p (b < p). -/
theorem dvd_sub_iff (P : Nat) (hP : 0 < P) (B b : Nat) (hb : b < P) :
    LibIntDvdB.idvB P (Z.add (Z.mul (1 : Nat) (b : Int)) (Z.neg (B : Int))) = decide (b = LibMod.md P B) := by
  have hs := LibMod.spec P B
  cases hd : decide (b = LibMod.md P B) with
  | true =>
    have e := of_decide_eq_true hd
    refine LibIntDvdB.idvB_complete P hP _ ⟨Z.neg ((LibMod.dv P B : Nat) : Int), ?_⟩
    have hB : (B : Int) = Z.add (Z.mul (P : Int) ((LibMod.dv P B : Nat) : Int)) (b : Int) := by
      rw [e]; show ((B : Nat) : Int) = ((P * LibMod.dv P B : Nat) : Int) + ((LibMod.md P B : Nat) : Int)
      rw [← Int.natCast_add, ← hs]
    rw [hB]; show Z.add (Z.mul Z.one (b : Int)) _ = _; lib_ring
  | false =>
    cases hi : LibIntDvdB.idvB P (Z.add (Z.mul (1 : Nat) (b : Int)) (Z.neg (B : Int))) with
    | false => rfl
    | true =>
      obtain ⟨t, ht⟩ := LibIntDvdB.idvB_sound _ _ hi
      have e := LibGamma0Coset.diff_zero P b (LibMod.md P B) hb (LibMod.md_lt hP B)
        ⟨Z.add t ((LibMod.dv P B : Nat) : Int), by
          have hB : (B : Int) = Z.add (Z.mul (P : Int) ((LibMod.dv P B : Nat) : Int)) ((LibMod.md P B : Nat) : Int) := by
            show ((B : Nat) : Int) = ((P * LibMod.dv P B : Nat) : Int) + ((LibMod.md P B : Nat) : Int)
            rw [← Int.natCast_add, ← hs]
          calc Z.add (b : Int) (Z.neg ((LibMod.md P B : Nat) : Int))
              = Z.add (Z.add (Z.mul Z.one (b : Int)) (Z.neg (B : Int)))
                  (Z.add (B : Int) (Z.neg ((LibMod.md P B : Nat) : Int))) := by lib_ring
            _ = _ := by rw [show Z.mul Z.one (b : Int) = Z.mul ((1 : Nat) : Int) (b : Int) from rfl, ht, hB]; lib_ring⟩
      exact absurd e (of_decide_eq_false hd)

/-- With p | A, the condition p | A b − B is p | B. -/
theorem dvd_shift (P A B b : Nat) (hP : 0 < P) (hA : P ∣ A) :
    LibIntDvdB.idvB P (Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (B : Int))) = LibIntDvdB.idvB P (B : Int) := by
  obtain ⟨a, ha⟩ := hA
  have eA : (A : Int) = Z.mul (P : Int) (a : Int) := by rw [ha, Int.natCast_mul]; rfl
  cases hB : LibIntDvdB.idvB P (B : Int) with
  | true =>
    obtain ⟨c, hc⟩ := LibIntDvdB.idvB_sound _ _ hB
    exact LibIntDvdB.idvB_complete P hP _ ⟨Z.add (Z.mul (a : Int) (b : Int)) (Z.neg c), by rw [eA, hc]; lib_ring⟩
  | false =>
    cases hi : LibIntDvdB.idvB P (Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (B : Int))) with
    | false => rfl
    | true =>
      obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hi
      exact absurd ⟨Z.add (Z.mul (a : Int) (b : Int)) (Z.neg s), by
        calc (B : Int) = Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (Z.add (Z.mul (A : Int) (b : Int)) (Z.neg (B : Int)))) := by lib_ring
          _ = _ := by rw [hs, eA]; lib_ring⟩ (LibIntDvdB.idvB_false P hP _ hB)

/-- **Partner count** of a representative of determinant p (n + 1). -/
theorem count_z (q n' N' : Nat) (hN : (q + 2) * (n' + 1) = N' + 1) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (hpp : ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1) (A B D : Nat) (hz : validB N' (A, B, D) = true) :
    sum K (fun pr => indK K (prodRel (q + 1) n' N' pr (A, B, D))) (pairL (box (q + 3)) (box (n' + 2)))
      = K.add K.one (sum K (fun _ => indK K (allB q A B D)) (rng (q + 2))) := by
  have hP0 : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  obtain ⟨hAD, _⟩ := valid_spec hz
  dsimp only at hAD
  rw [sum_pairL, sum_ext K _ _ (fun x => inner_vx K q n' N' (A, B, D) x), sum_prime K q hP,
    phi_top K q n' N' hN A B D hz]
  cases hA : LibIntDvdB.idvB (q + 2) (A : Int) with
  | false =>
    have eA : A = 1 := hpp A ⟨D, hAD.symm⟩ (fun h => LibIntDvdB.idvB_false (q + 2) hP0 _ hA (dv_of_nat _ _ h))
    subst eA
    have eD : D = (q + 2) * (n' + 1) := by rw [hN, ← hAD, Nat.one_mul]
    rw [sum_ext_mem K _ _ (rng (q + 2)) (fun b hb => by
      rw [psi_bot K q n' N' hN 1 B D (n' + 1) hz eD b (LibBinom.mem_rng hb),
        dvd_sub_iff (q + 2) hP0 B b (LibBinom.mem_rng hb)]),
      onehot_rng K _ (q + 2) (LibMod.md_lt hP0 B)]
    unfold allB; rw [hA]
    show K.add K.zero K.one = K.add K.one (sum K (fun _ => K.zero) (rng (q + 2)))
    rw [sum_zero, K.zero_add, add_zero' K]
  | true =>
    have hAn := nat_of_dv _ _ (LibIntDvdB.idvB_sound _ _ hA)
    cases hD : LibIntDvdB.idvB (q + 2) (D : Int) with
    | false =>
      rw [sum_ext K _ (fun _ => K.zero) (fun b =>
        psi_bot_zero K q n' N' A B D (fun h => LibIntDvdB.idvB_false (q + 2) hP0 _ hD (dv_of_nat _ _ h)) b), sum_zero]
      unfold allB; rw [hA, hD, and_false']
      show K.add K.one K.zero = K.add K.one (sum K (fun _ => K.zero) (rng (q + 2)))
      rw [sum_zero]
    | true =>
      obtain ⟨Dy, hDy⟩ := nat_of_dv _ _ (LibIntDvdB.idvB_sound _ _ hD)
      rw [sum_ext_mem K _ _ (rng (q + 2)) (fun b hb => by
        rw [psi_bot K q n' N' hN A B D Dy hz hDy b (LibBinom.mem_rng hb), dvd_shift (q + 2) A B b hP0 hAn])]
      unfold allB; rw [hA, hD, and_true']
      rfl
end

section
variable {V : Type} (K : CRing V)

/-- **The T_p T_n recursion** (lattice form). -/
theorem hecke_pp (q n' N' : Nat) (hN : (q + 2) * (n' + 1) = N' + 1) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (hpp : ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (ω : V × V) :
    Tlat K (q + 1) (fun w => Tlat K n' f w) ω
      = K.add (Tlat K N' f ω)
          (sum (toSemi K) (fun z => K.mul (indK (toSemi K) (validB N' z))
            (K.mul (sum (toSemi K) (fun _ => indK (toSemi K) (allB q z.1 z.2.1 z.2.2)) (rng (q + 2)))
              (f (actC K (Ut z) ω)))) (box (N' + 2))) := by
  unfold Tlat
  have eL : sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB (q + 1) x))
      (sum (toSemi K) (fun y => K.mul (indK (toSemi K) (validB n' y)) (f (actC K (Ut y) (actC K (Ut x) ω)))) (box (n' + 2))))
      (box (q + 1 + 2))
      = sum (toSemi K) (fun p : Tri × Tri => K.mul (indK (toSemi K) (validB (q + 1) p.1))
          (K.mul (indK (toSemi K) (validB n' p.2)) (f (actC K (mmul Z (Ut p.2) (Ut p.1)) ω))))
          (pairL (box (q + 1 + 2)) (box (n' + 2))) := by
    rw [sum_pairL]
    refine sum_ext (toSemi K) _ _ (fun x => ?_) _
    rw [show K.mul (indK (toSemi K) (validB (q + 1) x)) _ = (toSemi K).mul (indK (toSemi K) (validB (q + 1) x)) _ from rfl, mul_sum]
    exact sum_ext (toSemi K) _ _ (fun y => by
      show K.mul _ (K.mul _ (f (actC K (Ut y) (actC K (Ut x) ω)))) = K.mul _ (K.mul _ (f (actC K (mmul Z (Ut y) (Ut x)) ω)))
      rw [actC_mul]) _
  rw [eL]
  rw [LibRelSumW.rel_sum_count (toSemi K) (fun p z => prodRel (q + 1) n' N' p z) _ (box (N' + 2)) _
    (fun z => K.mul (indK (toSemi K) (validB N' z)) (f (actC K (Ut z) ω))) (fun p => ?_) (fun p z hr => ?_)]
  · rw [show K.add (sum (toSemi K) _ (box (N' + 2))) (sum (toSemi K) _ (box (N' + 2)))
        = (toSemi K).add (sum (toSemi K) _ (box (N' + 2))) (sum (toSemi K) _ (box (N' + 2))) from rfl, ← sum_add]
    refine sum_ext (toSemi K) _ _ (fun z => ?_) _
    obtain ⟨A, B, D⟩ := z
    cases hvz : validB N' (A, B, D) with
    | false =>
      show K.mul _ (K.mul K.zero _) = K.add (K.mul K.zero _) (K.mul K.zero _)
      lib_ring
    | true =>
      show (toSemi K).mul (sum (toSemi K) (fun pr => indK (toSemi K) (prodRel (q + 1) n' N' pr (A, B, D)))
          (pairL (box (q + 3)) (box (n' + 2)))) _ = _
      rw [count_z (toSemi K) q n' N' hN hP hpp A B D hvz]
      show K.mul (K.add K.one (sum (toSemi K) (fun _ => indK (toSemi K) (allB q A B D)) (rng (q + 2)))) (K.mul K.one _)
        = K.add (K.mul K.one _) (K.mul K.one (K.mul (sum (toSemi K) (fun _ => indK (toSemi K) (allB q A B D)) (rng (q + 2))) _))
      lib_ring
  · obtain ⟨x, y⟩ := p
    cases hvx : validB (q + 1) x with
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
    | true =>
      cases hvy : validB n' y with
      | false =>
        show K.mul _ (K.mul K.one (K.mul K.zero _)) = K.mul K.one (K.mul K.zero _)
        lib_ring
      | true =>
        rw [pair_count (toSemi K) (q + 1) n' N' hN x y hvx hvy]; exact (toSemi K).one_mul _
  · obtain ⟨x, y⟩ := p
    obtain ⟨hvx, hvy, hvz, hA, hD, b, hb⟩ := prodRel_spec hr
    rw [hvx, hvy, hvz]
    show K.mul K.one (K.mul K.one _) = K.mul K.one _
    have hm : mmul Z (Ut y) (Ut x) = mmul Z (e12 Z b) (Ut z) := by
      obtain ⟨A, B, D⟩ := z
      dsimp only at hA hD hb
      show mmul Z (Ut y) (Ut x) = mmul Z (e12 Z b) (LibHeckeAct.U A B D)
      rw [e12_U b A B D (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int))) hb]
      apply m2_ext
      · show Z.add (Z.mul (y.1 : Int) (x.1 : Int)) (Z.mul (y.2.1 : Int) Z.zero) = (A : Int)
        rw [← hA, Int.natCast_mul]; show _ = Z.mul _ _; lib_ring
      · show Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int)) = _
        rfl
      · show Z.add (Z.mul Z.zero (x.1 : Int)) (Z.mul (y.2.2 : Int) Z.zero) = Z.zero; lib_ring
      · show Z.add (Z.mul Z.zero (x.2.1 : Int)) (Z.mul (y.2.2 : Int) (x.2.2 : Int)) = (D : Int)
        rw [← hD, Int.natCast_mul]; show _ = Z.mul _ _; lib_ring
    rw [hm, actC_mul, hfT b]; lib_ring
end

end LibHeckePPr

#print axioms LibHeckePPr.and_false'
#print axioms LibHeckePPr.and_true'
#print axioms LibHeckePPr.rel_vx
#print axioms LibHeckePPr.inner_vx
#print axioms LibHeckePPr.dvd_sub_iff
#print axioms LibHeckePPr.dvd_shift
#print axioms LibHeckePPr.count_z
#print axioms LibHeckePPr.hecke_pp
