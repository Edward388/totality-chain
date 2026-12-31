/-
  ym/SphStrict — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30b-3): the moment of the sphere is strictly positive.
    lm0 … lm3   the coordinates of a product of quaternions
    lm_lip      the product with a unit quaternion moves points at distance h to points at distance 4 h
    lm_cj       (x σ̄) σ = x for a unit quaternion σ
    strict      **a polynomial ≥ 0 at every rational unit quaternion with moment 0 vanishes at every rational unit quaternion**: if it is
                positive at x, finitely many rotations of it (ym/SphNet) have a sum bounded below on the sphere, and all have moment 0
  Lean 4 core only, no axioms.
-/
import ym.SphNet
import ym.BgPlaq

namespace SphStrict

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.HaarScale SphPos HomPos RadMom LeftInv SphNet
open SU2Char (cN)
open YMChain (Pos)
open BoxModes (li)
open GaussQuat (qL)

theorem lm0 (τ ρ : Nat → Q) : lm τ ρ 0 = (ratR.add (ratR.mul (τ 0) (ρ 0)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ρ 1)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ρ 2)) (ratR.mul (ratR.neg (τ 3)) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem lm1 (τ ρ : Nat → Q) : lm τ ρ 1 = (ratR.add (ratR.mul (τ 1) (ρ 0)) (ratR.add (ratR.mul (τ 0) (ρ 1)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ρ 2)) (ratR.mul (τ 2) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 1) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (τ 2) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem lm2 (τ ρ : Nat → Q) : lm τ ρ 2 = (ratR.add (ratR.mul (τ 2) (ρ 0)) (ratR.add (ratR.mul (τ 3) (ρ 1)) (ratR.add (ratR.mul (τ 0) (ρ 2)) (ratR.mul (ratR.neg (τ 1)) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 2) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (τ 3) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem lm3 (τ ρ : Nat → Q) : lm τ ρ 3 = (ratR.add (ratR.mul (τ 3) (ρ 0)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ρ 1)) (ratR.add (ratR.mul (τ 1) (ρ 2)) (ratR.mul (τ 0) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 3) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (τ 1) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem lin4 (a b c d p q r s h : Q) (ha : ab ratR ratO a ratR.one) (hb : ab ratR ratO b ratR.one) (hc : ab ratR ratO c ratR.one) (hd : ab ratR ratO d ratR.one)
    (hp : ab ratR ratO p h) (hq : ab ratR ratO q h) (hr : ab ratR ratO r h) (hs : ab ratR ratO s h) :
    ab ratR ratO (ratR.add (ratR.mul a p) (ratR.add (ratR.mul b q) (ratR.add (ratR.mul c r) (ratR.mul d s)))) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) h) := by
  have t := ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ ha hp) (ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ hb hq)
    (ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ hc hr) (TrunProd.ab_mul2 _ _ _ _ hd hs)))
  exact ab_le ratR ratO _ _ _ t (R2aAbs.leq ratR ratO _ _ (by lib_ring))

theorem lm_lip (τ x y : Nat → Q) (h : Q) (hτ : n4 τ = ratR.one) (n : Nr (up x) (up y) h) : Nr (up (lm τ x)) (up (lm τ y)) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) h) := by
  have t := up_le τ hτ
  have t0 : ab ratR ratO (τ 0) ratR.one := t 0
  have t1 : ab ratR ratO (τ 1) ratR.one := t 1
  have t2 : ab ratR ratO (τ 2) ratR.one := t 2
  have t3 : ab ratR ratO (τ 3) ratR.one := t 3
  have n0 : ab ratR ratO (ratR.add (y 0) (ratR.neg (x 0))) h := n 0
  have n1 : ab ratR ratO (ratR.add (y 1) (ratR.neg (x 1))) h := n 1
  have n2 : ab ratR ratO (ratR.add (y 2) (ratR.neg (x 2))) h := n 2
  have n3 : ab ratR ratO (ratR.add (y 3) (ratR.neg (x 3))) h := n 3
  have s1 := TrBox.ab_neg _ _ t1
  have s2 := TrBox.ab_neg _ _ t2
  have s3 := TrBox.ab_neg _ _ t3
  have df : ∀ a b c d p q r s p' q' r' s' : Q, ratR.add (ratR.add (ratR.mul a p) (ratR.add (ratR.mul b q) (ratR.add (ratR.mul c r) (ratR.mul d s))))
      (ratR.neg (ratR.add (ratR.mul a p') (ratR.add (ratR.mul b q') (ratR.add (ratR.mul c r') (ratR.mul d s'))))) =
      ratR.add (ratR.mul a (ratR.add p (ratR.neg p'))) (ratR.add (ratR.mul b (ratR.add q (ratR.neg q'))) (ratR.add (ratR.mul c (ratR.add r (ratR.neg r'))) (ratR.mul d (ratR.add s (ratR.neg s'))))) :=
    fun a b c d p q r s p' q' r' s' => by lib_ring
  intro v
  match v with
  | 0 =>
    show ab ratR ratO (ratR.add (lm τ y 0) (ratR.neg (lm τ x 0))) _
    rw [lm0, lm0, df]
    exact lin4 _ _ _ _ _ _ _ _ h t0 s1 s2 s3 n0 n1 n2 n3
  | 1 =>
    show ab ratR ratO (ratR.add (lm τ y 1) (ratR.neg (lm τ x 1))) _
    rw [lm1, lm1, df]
    exact lin4 _ _ _ _ _ _ _ _ h t1 t0 s3 t2 n0 n1 n2 n3
  | 2 =>
    show ab ratR ratO (ratR.add (lm τ y 2) (ratR.neg (lm τ x 2))) _
    rw [lm2, lm2, df]
    exact lin4 _ _ _ _ _ _ _ _ h t2 t3 t0 s1 n0 n1 n2 n3
  | _ + 3 =>
    show ab ratR ratO (ratR.add (lm τ y 3) (ratR.neg (lm τ x 3))) _
    rw [lm3, lm3, df]
    exact lin4 _ _ _ _ _ _ _ _ h t3 s2 t1 t0 n0 n1 n2 n3

/-- the conjugate -/
def cj (σ : Nat → Q) : Nat → Q := pt4 (σ 0) (ratR.neg (σ 1)) (ratR.neg (σ 2)) (ratR.neg (σ 3))

theorem cj_un (σ : Nat → Q) (h : n4 σ = ratR.one) : n4 (cj σ) = ratR.one := by
  rw [← h]
  show ratR.add (ratR.add (ratR.mul (σ 0) (σ 0)) (ratR.mul (ratR.neg (σ 1)) (ratR.neg (σ 1)))) (ratR.add (ratR.mul (ratR.neg (σ 2)) (ratR.neg (σ 2))) (ratR.mul (ratR.neg (σ 3)) (ratR.neg (σ 3)))) =
    ratR.add (ratR.add (ratR.mul (σ 0) (σ 0)) (ratR.mul (σ 1) (σ 1))) (ratR.add (ratR.mul (σ 2) (σ 2)) (ratR.mul (σ 3) (σ 3)))
  lib_ring

theorem lm_cj (x σ : Nat → Q) (h : n4 σ = ratR.one) : up (lm (lm x (cj σ)) σ) = up x := by
  have u : ratR.add (ratR.add (ratR.mul (σ 0) (σ 0)) (ratR.mul (σ 1) (σ 1))) (ratR.add (ratR.mul (σ 2) (σ 2)) (ratR.mul (σ 3) (σ 3))) = ratR.one := h
  have c0 : cj σ 0 = σ 0 := rfl
  have c1 : cj σ 1 = ratR.neg (σ 1) := rfl
  have c2 : cj σ 2 = ratR.neg (σ 2) := rfl
  have c3 : cj σ 3 = ratR.neg (σ 3) := rfl
  have fin : ∀ a b : Q, a = ratR.mul b (ratR.add (ratR.add (ratR.mul (σ 0) (σ 0)) (ratR.mul (σ 1) (σ 1))) (ratR.add (ratR.mul (σ 2) (σ 2)) (ratR.mul (σ 3) (σ 3)))) → a = b := fun a b e => by
    rw [u] at e
    exact e.trans (by lib_ring)
  have e0 : lm (lm x (cj σ)) σ 0 = x 0 := fin _ _ (by
    rw [lm0, lm0, lm1, lm2, lm3, c0, c1, c2, c3]
    lib_ring)
  have e1 : lm (lm x (cj σ)) σ 1 = x 1 := fin _ _ (by
    rw [lm1, lm0, lm1, lm2, lm3, c0, c1, c2, c3]
    lib_ring)
  have e2 : lm (lm x (cj σ)) σ 2 = x 2 := fin _ _ (by
    rw [lm2, lm0, lm1, lm2, lm3, c0, c1, c2, c3]
    lib_ring)
  have e3 : lm (lm x (cj σ)) σ 3 = x 3 := fin _ _ (by
    rw [lm3, lm0, lm1, lm2, lm3, c0, c1, c2, c3]
    lib_ring)
  unfold SphNet.up
  rw [e0, e1, e2, e3]

/-! ## sums of rotations -/

/-- F after the product with τ -/
def rt (τ : Nat → Q) (F : MP) : MP := subst (Lsub (qL ratR (τ 0) (τ 1) (τ 2) (τ 3))) F

theorem ev_rt (τ ρ : Nat → Q) (F : MP) : evP ρ (rt τ F) = evP (lm τ ρ) F := evP_subst ρ _ F

theorem mom_li {A : Type} (G : A → MP) : ∀ l : List A, (∀ a, a ∈ l → momP (G a) = ratR.zero) → momP (li G l) = ratR.zero
  | [], _ => rfl
  | a :: l, h => by
    show momP (G a ++ li G l) = _
    refine (HaarLin.momP_app _ _).trans ?_
    rw [h a (List.Mem.head _), mom_li G l (fun b hb => h b (List.Mem.tail _ hb))]
    show ratR.add ratR.zero ratR.zero = ratR.zero
    lib_ring

theorem vl_li {A : Type} (G : A → MP) : ∀ l : List A, (∀ a, a ∈ l → MPIdent.VarsLt 4 (G a)) → MPIdent.VarsLt 4 (li G l)
  | [], _ => fun _ h => nomatch h
  | a :: l, h => MPIdent.vl_app (h a (List.Mem.head _)) (vl_li G l (fun b hb => h b (List.Mem.tail _ hb)))

theorem ev_li {A : Type} (G : A → MP) (ρ : Nat → Q) : ∀ l : List A, (∀ a, a ∈ l → ratO.le ratR.zero (evP ρ (G a))) →
    ratO.le ratR.zero (evP ρ (li G l)) ∧ ∀ a, a ∈ l → ratO.le (evP ρ (G a)) (evP ρ (li G l))
  | [], _ => ⟨ratO.le_refl _, fun _ h => nomatch h⟩
  | b :: l, h => by
    obtain ⟨i, j⟩ := ev_li G ρ l (fun a ha => h a (List.Mem.tail _ ha))
    have e : evP ρ (li G (b :: l)) = ratR.add (evP ρ (G b)) (evP ρ (li G l)) := evP_add ρ (G b) (li G l)
    have k := h b (List.Mem.head _)
    rw [e]
    refine ⟨UVRec.nn_add ratR ratO _ _ k i, fun a ha => ?_⟩
    cases ha with
    | head => exact UVRec.of_cert ratR ratO _ _ _ i (by lib_ring)
    | tail _ q => exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ k (UVRec.to_sub ratR ratO _ _ (j a q))) (by lib_ring)

theorem mom_c (c : Q) : momP (mpC c) = c := by
  show ratR.add (ratR.mul c (momMono [])) ratR.zero = c
  rw [show momMono [] = ratR.one from rfl]
  lib_ring

/-- a polynomial ≥ k on the sphere has moment ≥ k -/
theorem mom_ge (P : MP) (hP : MPIdent.VarsLt 4 P) (k : Q) (h : ∀ ρ, n4 ρ = ratR.one → ratO.le k (evP ρ P)) : ratO.le k (momP P) := by
  have t := sph_pos (mpAdd P (mpC (ratR.neg k))) (MPIdent.vl_app hP (fun t ht v hv => by
    cases ht with
    | head => exact nomatch hv
    | tail _ q => exact nomatch q)) (fun ρ hρ => by
      rw [evP_add, evP_C]
      exact UVRec.to_sub ratR ratO _ _ (h ρ hρ))
  have e : momP (mpAdd P (mpC (ratR.neg k))) = ratR.add (momP P) (ratR.neg k) := (HaarLin.momP_app _ _).trans (by
    rw [mom_c]
    rfl)
  rw [e] at t
  exact UVRec.of_sub ratR ratO _ _ t

/-- **the moment is strictly positive** -/
theorem strict (F : MP) (hF : MPIdent.VarsLt 4 F) (h0 : ∀ ρ, n4 ρ = ratR.one → ratO.le ratR.zero (evP ρ F)) (hz : momP F = ratR.zero) (x : Nat → Q) (hx : n4 x = ratR.one) :
    evP x F = ratR.zero := by
  cases LibSqrtLip.decQ (evP x F) ratR.zero with
  | isTrue e => exact e
  | isFalse e =>
    exfalso
    have ha : Pos ratR ratO (evP x F) := ⟨h0 x hx, e⟩
    obtain ⟨C, hC, lp⟩ := poly_lip F
    have f0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) := UVRec.nn_add ratR ratO _ _ one_nn (UVRec.nn_add ratR ratO _ _ one_nn (UVRec.nn_add ratR ratO _ _ one_nn one_nn))
    have pM : Pos ratR ratO (ratR.add (ratR.mul C (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one)))) ratR.one) := HomPos.pos_ge _ (UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hC f0) (by lib_ring))
    have iM : ratR.mul (ratR.add (ratR.mul C (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one)))) ratR.one) (invQ (ratR.add (ratR.mul C (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one)))) ratR.one)) = ratR.one := mul_invQ _ pM.2
    have pj := inv_pos _ pM
    generalize invQ (ratR.add (ratR.mul C (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one)))) ratR.one) = j at iM pj
    have hh := pos_mul _ _ ha pj
    -- C (4 h) = a − h for h = a j
    have eh : ratR.add (evP x F) (ratR.neg (ratR.mul C (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul (evP x F) j)))) = ratR.mul (evP x F) j := by
      refine Eq.trans (b := ratR.add (ratR.mul (evP x F) (ratR.mul (ratR.add (ratR.mul C (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one)))) ratR.one) j)) (ratR.neg (ratR.mul C (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul (evP x F) j))))) ?_ (by lib_ring)
      rw [iM]
      lib_ring
    generalize ratR.mul (evP x F) j = h at hh eh
    obtain ⟨l, l1, l2⟩ := net h hh
    have un : ∀ σ, σ ∈ l → n4 (lm x (cj σ)) = ratR.one := fun σ hσ => BgPlaq.lm_un _ _ hx (cj_un σ (l1 σ hσ).1)
    have t := mom_ge (li (fun σ => rt (lm x (cj σ)) F) l) (vl_li _ l (fun σ _ => MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) F)) h (fun ρ hρ => by
      obtain ⟨σ, hσ, n⟩ := l2 ρ hρ
      have uσ := (l1 σ hσ).1
      have uτ := un σ hσ
      have g := (ev_li (fun σ => rt (lm x (cj σ)) F) ρ l (fun σ' hσ' => by
        show ratO.le ratR.zero (evP ρ (rt (lm x (cj σ')) F))
        rw [ev_rt]
        exact h0 _ (BgPlaq.lm_un _ _ (un σ' hσ') hρ))).2 σ hσ
      refine ratO.le_trans _ _ _ ?_ g
      show ratO.le h (evP ρ (rt (lm x (cj σ)) F))
      rw [ev_rt, ev_v4 _ F hF]
      have n' : Nr (up σ) (up ρ) h := fun v => by
        have m : ∀ v, ab ratR ratO (ratR.add (up σ v) (ratR.neg (up ρ v))) h := fun v => by
          match v with
          | 0 => exact n 0
          | 1 => exact n 1
          | 2 => exact n 2
          | _ + 3 => exact n 3
        have q := TrBox.ab_neg _ _ (m v)
        rw [show ratR.neg (ratR.add (up σ v) (ratR.neg (up ρ v))) = ratR.add (up ρ v) (ratR.neg (up σ v)) by lib_ring] at q
        exact q
      have k := lp _ _ _ (up_le _ (BgPlaq.lm_un _ _ uτ uσ)) (up_le _ (BgPlaq.lm_un _ _ uτ hρ)) (lm_lip _ _ _ h uτ n')
      rw [lm_cj x σ uσ] at k
      have e1 : evP (up x) F = evP x F := (ev_v4 x F hF).symm
      rw [e1] at k
      have k2 := UVRec.to_sub ratR ratO _ _ k.2
      show ratO.le h (evP (up (lm (lm x (cj σ)) ρ)) F)
      exact UVRec.of_cert ratR ratO _ _ _ k2 (Eq.trans (b := ratR.add (evP (up (lm (lm x (cj σ)) ρ)) F) (ratR.neg (ratR.add (evP x F) (ratR.neg (ratR.mul C (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) h)))))) (by rw [eh]) (by lib_ring)))
    rw [mom_li _ l (fun σ hσ => by
      show momP (rt (lm x (cj σ)) F) = ratR.zero
      exact (mom_rot _ (un σ hσ) F hF).trans hz)] at t
    exact hh.2 (ratO.le_antisymm _ _ t hh.1)

end SphStrict

#print axioms SphStrict.lm3
#print axioms SphStrict.lin4
#print axioms SphStrict.lm_lip
#print axioms SphStrict.cj_un
#print axioms SphStrict.lm_cj
#print axioms SphStrict.mom_li
#print axioms SphStrict.ev_li
#print axioms SphStrict.mom_c
#print axioms SphStrict.mom_ge
#print axioms SphStrict.strict
