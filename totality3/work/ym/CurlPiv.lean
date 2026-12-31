/-
  ym/CurlPiv — T45, CL1-b3 (Band0, region of BandP, step 47m-15bd): the gauge-fixed form of a box has pivots.
    grid   F + c Σ_i Σ_j Σ_k (Σ_l A_(ijk)l B_l)² has pivots if F has and c ≥ 0
    mass   the sum of the squares of the field on the links is Σ_l B_l², since the links of the tree carry 0
    ex     **the form |curl B|² + μ |B|² on the links off the tree has pivots**, for every μ > 0
  The maps and the numbering are those of ym/GaugeLow.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ScalDbl

namespace CurlPiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox GaugeLow
open PivAdd (PD pd)
open PivMove (dg dg_s dg_ok)
open PivFun (Is su)
open ModeSum (su_ext su_mul su_zero)
open NumSys (Nm' bas kr t_su)
open RootLow (cj o1)
open RootTop (cz)

theorem one (n : Nat) (c : Q) (hc : Pos ratR ratO c) : Is n (dg c n) (fun f => ratR.mul c (su n (fun q => ratR.mul (f q) (f q)))) := ⟨dg_ok _ hc n, fun f => by rw [dg_s, PivFun.nr_tv]⟩

/-- **sums of squares may be added** -/
theorem row (b N : Nat) (A : Nat → Nat → Nat → Q) (c : Q) (c0 : ratO.le ratR.zero c) (F : (Nat → Q) → Q) (D : PD b) (hD : Is b D F) : ∀ m, ∃ E : PD b,
    Is b E (fun B => ratR.add (F B) (ratR.mul c (su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A j k l) (B l))) (su b (fun l => ratR.mul (A j k l) (B l))))))))
  | 0 => ⟨D, hD.1, fun B => (hD.2 B).trans (by
      show F B = ratR.add (F B) (ratR.mul c ratR.zero)
      generalize F B = z
      lib_ring)⟩
  | m + 1 => by
    obtain ⟨E, hE⟩ := row b N A c c0 F D hD m
    obtain ⟨E', h'⟩ := PivSum.plus b N E _ hE (dg ratR.one N) _ (one N _ (HomPos.pos_ge _ (ratO.le_refl _))) c c0 (A m)
    refine ⟨E', h'.1, fun B => (h'.2 B).trans ?_⟩
    show ratR.add (ratR.add (F B) (ratR.mul c (su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A j k l) (B l))) (su b (fun l => ratR.mul (A j k l) (B l)))))))) (ratR.mul c (ratR.mul ratR.one (su N (fun k => ratR.mul (su b (fun l => ratR.mul (A m k l) (B l))) (su b (fun l => ratR.mul (A m k l) (B l))))))) =
      ratR.add (F B) (ratR.mul c (ratR.add (su N (fun k => ratR.mul (su b (fun l => ratR.mul (A m k l) (B l))) (su b (fun l => ratR.mul (A m k l) (B l))))) (su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A j k l) (B l))) (su b (fun l => ratR.mul (A j k l) (B l))))))))
    generalize su N (fun k => ratR.mul (su b (fun l => ratR.mul (A m k l) (B l))) (su b (fun l => ratR.mul (A m k l) (B l)))) = x
    generalize su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A j k l) (B l))) (su b (fun l => ratR.mul (A j k l) (B l))))) = y
    generalize F B = z
    lib_ring

theorem grid (b N m : Nat) (A : Nat → Nat → Nat → Nat → Q) (c : Q) (c0 : ratO.le ratR.zero c) (F : (Nat → Q) → Q) (D : PD b) (hD : Is b D F) : ∀ n, ∃ E : PD b,
    Is b E (fun B => ratR.add (F B) (ratR.mul c (su n (fun i => su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A i j k l) (B l))) (su b (fun l => ratR.mul (A i j k l) (B l)))))))))
  | 0 => ⟨D, hD.1, fun B => (hD.2 B).trans (by
      show F B = ratR.add (F B) (ratR.mul c ratR.zero)
      generalize F B = z
      lib_ring)⟩
  | n + 1 => by
    obtain ⟨E, hE⟩ := grid b N m A c c0 F D hD n
    obtain ⟨E', h'⟩ := row b N (A n) c c0 _ E hE m
    refine ⟨E', h'.1, fun B => (h'.2 B).trans ?_⟩
    show ratR.add (ratR.add (F B) (ratR.mul c (su n (fun i => su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A i j k l) (B l))) (su b (fun l => ratR.mul (A i j k l) (B l))))))))) (ratR.mul c (su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A n j k l) (B l))) (su b (fun l => ratR.mul (A n j k l) (B l))))))) =
      ratR.add (F B) (ratR.mul c (ratR.add (su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A n j k l) (B l))) (su b (fun l => ratR.mul (A n j k l) (B l)))))) (su n (fun i => su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A i j k l) (B l))) (su b (fun l => ratR.mul (A i j k l) (B l)))))))))
    generalize su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A n j k l) (B l))) (su b (fun l => ratR.mul (A n j k l) (B l))))) = x
    generalize su n (fun i => su m (fun j => su N (fun k => ratR.mul (su b (fun l => ratR.mul (A i j k l) (B l))) (su b (fun l => ratR.mul (A i j k l) (B l)))))) = y
    generalize F B = z
    lib_ring

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb 4 (r + a) (a + b) σ t1 t2)

/-- the gauge-fixed form with the mass μ -/
def Hf (s : (X → Q) → Q) (U : Nat → (X → Q) → X → Q) (r a : Nat) (κ' : X → Nat) (σ : Nat → Nat) (μ : Q) (B : Nat → Q) : Q :=
  ratR.add (cB (s := s) U 4 (Bf a κ' (fun i y => σ ((r + a) * i + y)) B)) (ratR.mul μ (su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i))))

theorem cj_1 (B : Nat → Q) (j : Nat) (h : j < a) : cj a (fun _ => ratR.zero) B j = ratR.zero := BoxPiv.pick_t _ _ h _
theorem cj_2 (B : Nat → Q) (j : Nat) : cj a (fun _ => ratR.zero) B (a + j) = B j := by
  unfold cj
  rw [BoxPiv.pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right a j)), PivCat.sb_ad]

include hN hb in
/-- **the mass on the links** -/
theorem mass (B : Nat → Q) : su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)) = su b (fun l => ratR.mul (B l) (B l)) := by
  have e : ∀ i, i < 4 → nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i) = su (r + a) (fun y => ratR.mul (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + y))) (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + y)))) := fun i _ =>
    s_n (r + a) κ κ' hN _ _ (fun y hy => by
      show ratR.mul (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' (κ y)))) (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' (κ y)))) = _
      rw [hN.2.2.1 y hy])
  rw [su_ext 4 _ _ e]
  refine (GaugeLow.sum hb (fun l => ratR.mul (cj a (fun _ => ratR.zero) B l) (cj a (fun _ => ratR.zero) B l))).trans ?_
  rw [BoxPiv.su_spl, su_ext a _ (fun _ => ratR.zero) (fun j hj => by
    rw [cj_1 a B j hj]
    lib_ring), su_zero, su_ext b _ (fun l => ratR.mul (B l) (B l)) (fun j _ => by rw [cj_2 a B j])]
  generalize su b (fun l => ratR.mul (B l) (B l)) = z
  lib_ring

include o in
theorem cu_e (n : Nat) (A B : Nat → X → Q) (h : ∀ i, i < n → ∀ x, A i x = B i x) (i j : Nat) (hi : i < n) (hj : j < n) (x : X) : cu U A i j x = cu U B i j x := by
  unfold cu df
  rw [(o i).lT.ex _ _ (h j hj) x, (o j).lT.ex _ _ (h i hi) x, h i hi x, h j hj x]

include o in
theorem cu_l (ν : Nat → Nat → Nat) (i j : Nat) : Ln (fun (A : Nat → Q) (x : X) => cu U (fl κ' ν A) i j x) := ⟨fun f g h x => cu_e U R o (i + j + 1) _ _ (fun i _ y => h _) i j (Nat.lt_succ_of_le (Nat.le_add_right i j)) (Nat.lt_succ_of_le (Nat.le_add_left j i)) x, fun c f g x => by
  show ratR.add (ratR.add (U i (fun x => ratR.add (ratR.mul c (fl κ' ν f j x)) (fl κ' ν g j x)) x) (ratR.neg (ratR.add (ratR.mul c (fl κ' ν f j x)) (fl κ' ν g j x)))) (ratR.neg (ratR.add (U j (fun x => ratR.add (ratR.mul c (fl κ' ν f i x)) (fl κ' ν g i x)) x) (ratR.neg (ratR.add (ratR.mul c (fl κ' ν f i x)) (fl κ' ν g i x))))) =
    ratR.add (ratR.mul c (ratR.add (ratR.add (U i (fl κ' ν f j) x) (ratR.neg (fl κ' ν f j x))) (ratR.neg (ratR.add (U j (fl κ' ν f i) x) (ratR.neg (fl κ' ν f i x)))))) (ratR.add (ratR.add (U i (fl κ' ν g j) x) (ratR.neg (fl κ' ν g j x))) (ratR.neg (ratR.add (U j (fl κ' ν g i) x) (ratR.neg (fl κ' ν g i x)))))
  rw [(o i).lT.ln c _ _ x, (o j).lT.ln c _ _ x]
  generalize U i (fl κ' ν f j) x = x1
  generalize U j (fl κ' ν f i) x = x2
  generalize U i (fl κ' ν g j) x = x3
  generalize U j (fl κ' ν g i) x = x4
  generalize fl κ' ν f j x = x5
  generalize fl κ' ν f i x = x6
  generalize fl κ' ν g j x = x7
  generalize fl κ' ν g i x = x8
  lib_ring⟩

include o hN hb in
/-- **the curl in numbers** -/
theorem cu_m (B : Nat → Q) (i j k : Nat) (hi : i < 4) (hj : j < 4) : cu U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) i j (κ k) =
    su b (fun l => ratR.mul (cu U (fl κ' (fun i y => σ ((r + a) * i + y)) (bas (a + l))) i j (κ k)) (B l)) := by
  have l := cu_l U R o κ' (fun i y => σ ((r + a) * i + y)) i j
  have q := t_su l (κ k) (cj a (fun _ => ratR.zero) B) bas (a + b)
  have e : cu U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) i j (κ k) = su (a + b) (fun l => ratR.mul (cu U (fl κ' (fun i y => σ ((r + a) * i + y)) (bas l)) i j (κ k)) (cj a (fun _ => ratR.zero) B l)) := by
    refine Eq.trans (cu_e U R o 4 _ (fl κ' (fun i y => σ ((r + a) * i + y)) (fun y => su (a + b) (fun l => ratR.mul (cj a (fun _ => ratR.zero) B l) (bas l y)))) (fun i hi x => (kr _ _ (a + b) (hb.lt i _ hi (hN.1 x))).symm) i j hi hj (κ k)) (q.trans ?_)
    exact su_ext (a + b) _ _ (fun l _ => ratR.mul_comm _ _)
  exact e.trans (cz a b (fun l => cu U (fl κ' (fun i y => σ ((r + a) * i + y)) (bas l)) i j (κ k)) B)

include o hN hb in
/-- **the pivots of the gauge-fixed form** -/
theorem ex (μ : Q) (hμ : Pos ratR ratO μ) : ∃ D : PD b, Is b D (Hf s U r a κ' σ μ) := by
  obtain ⟨E, hE⟩ := grid b (r + a) 4 (fun i j k l => cu U (fl κ' (fun i y => σ ((r + a) * i + y)) (bas (a + l))) i j (κ k)) HalfOb.hf hf_nn _ (dg μ b) (one b μ hμ) 4
  refine ⟨E, hE.1, fun B => (hE.2 B).trans ?_⟩
  unfold Hf cB
  rw [mass r a b κ κ' hN σ t1 t2 hb B]
  refine (ratR.add_comm _ _).trans (congrArg (fun z => ratR.add (ratR.mul HalfOb.hf z) (ratR.mul μ (su b (fun l => ratR.mul (B l) (B l))))) (su_ext 4 _ _ (fun i hi => su_ext 4 _ _ (fun j hj => ?_))))
  exact (s_n (r + a) κ κ' hN _ _ (fun k _ => TimeNum.qs (cu_m U R o r a b κ κ' hN σ t1 t2 hb B i j k hi hj))).symm
end

end CurlPiv
#print axioms CurlPiv.one
#print axioms CurlPiv.row
#print axioms CurlPiv.grid
#print axioms CurlPiv.cj_1
#print axioms CurlPiv.cj_2
#print axioms CurlPiv.mass
#print axioms CurlPiv.cu_e
#print axioms CurlPiv.cu_l
#print axioms CurlPiv.cu_m
#print axioms CurlPiv.ex
