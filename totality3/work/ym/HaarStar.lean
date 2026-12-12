/-
  ym/HaarStar — T45C-g7a: every Haar integral of a gauge group is invariant under U ↦ U* (the inverse on G):
      h(p ∘ *) = h(p)   for every polynomial p in the first matrix,
  for G with IsGroup and equations in the first matrix.  Proof: with q = p ∘ *, exchanging the two links carries
  q(Y*X) to p(Y*X) (since (Y*X)* = X*Y), the two-link integral is unchanged by the exchange (HaarSwap), and
  integN 2 (r(Y*X)) = h(r) for every r (LeftStar).
    only_star     p ∘ * is again a polynomial in the first matrix
    swap_eval     the exchange of the links carries q(Y*X) to p(Y*X) (values)
    haar_star     h(p ∘ *) = h(p)
  Lean 4 core only, no axioms.
-/
import ym.LeftStar
import stmt.clay.StarMul

namespace HaarStar

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI PlaqAlg MatEval

theorem vl_look (N : Nat) (A : CM) (k : Nat)
    (hA : ∀ i j, i < N → j < N → MPIdent.VarsLt k (A i j).1 ∧ MPIdent.VarsLt k (A i j).2) (v : Nat) :
    ∀ L : List (Nat × Nat), (∀ p, p ∈ L → p.1 < N ∧ p.2 < N) → MPIdent.VarsLt k (lookupS N A v L)
  | [], _ => MPIdent.vl_C k zeroQ
  | (a, b) :: L, hL => by
    have hab := hL (a, b) (List.Mem.head _)
    exact MPIdent.vl_cond (hA a b hab.1 hab.2).1
      (MPIdent.vl_cond (hA a b hab.1 hab.2).2 (vl_look N A k hA v L (fun p hp => hL p (List.Mem.tail _ hp))) _) _

/-- **p ∘ * is a polynomial in the first matrix** -/
theorem only_star (N : Nat) (p : MP) : OnlyX N (atM N (cmStar (cmVar N 0)) p) := by
  have hv : ∀ v, MPIdent.VarsLt (2 * N * N) (sMat N (cmStar (cmVar N 0)) v) := fun v =>
    vl_look N _ _ (fun i j hi hj =>
      ⟨MPIdent.vl_V (by rw [Nat.zero_add]; exact coord_lt0 N j i hj hi),
       PlaqUnit.vl_scale _ _ (MPIdent.vl_V (by rw [Nat.zero_add]; exact coord_lt1 N j i hj hi))⟩)
      v (pairs N) (fun q hq => SMatLook.mem_pairs_lt N q hq)
  exact fun t ht v hv' => Nat.ble_eq_true_of_le (MPIdent.vl_subst hv p t ht v hv')

/-! ## the exchange of the links -/

theorem sw_X (N : Nat) (ρ : Nat → Q) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (fun v => ρ (HaarSwap.sw (2 * N * N) v)) (cmVar N 0) i j = evCM ρ (cmVar N (2 * N * N)) i j := by
  rw [ev_cmVar, ev_cmVar,
    HaarSwap.sw_lo (2 * N * N) (0 + 2 * (i * N + j)) (by rw [Nat.zero_add]; exact coord_lt0 N i j hi hj),
    HaarSwap.sw_lo (2 * N * N) (0 + 2 * (i * N + j) + 1) (by rw [Nat.zero_add]; exact coord_lt1 N i j hi hj),
    show 0 + 2 * (i * N + j) + 2 * N * N = 2 * N * N + 2 * (i * N + j) by lib_nat,
    show 0 + 2 * (i * N + j) + 1 + 2 * N * N = 2 * N * N + 2 * (i * N + j) + 1 by lib_nat]

theorem sw_Y (N : Nat) (ρ : Nat → Q) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (fun v => ρ (HaarSwap.sw (2 * N * N) v)) (cmVar N (2 * N * N)) i j = evCM ρ (cmVar N 0) i j := by
  rw [ev_cmVar, ev_cmVar, show 2 * N * N + 2 * (i * N + j) + 1 = (2 * (i * N + j) + 1) + 2 * N * N by lib_nat,
    show 2 * N * N + 2 * (i * N + j) = 2 * (i * N + j) + 2 * N * N by lib_nat,
    HaarSwap.sw_mid _ _ (coord_lt0 N i j hi hj), HaarSwap.sw_mid _ _ (coord_lt1 N i j hi hj), Nat.zero_add]

theorem neg_neg' (x : Q) : ratR.neg (ratR.neg x) = x := by lib_ring

/-- the matrices Y*X at ρ and (Y*X)* at the exchanged point, entry (j, i) -/
theorem star_entry (N : Nat) (ρ : Nat → Q) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (fun v => ρ (HaarSwap.sw (2 * N * N) v))
        (cmStar (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0))) i j =
      evCM ρ (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0)) i j := by
  have e := StarMul.star_mul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0) i j (fun v => ρ (HaarSwap.sw (2 * N * N) v))
  have e2 : evCM (fun v => ρ (HaarSwap.sw (2 * N * N) v)) (cmStar (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0))) i j =
      evCM (fun v => ρ (HaarSwap.sw (2 * N * N) v)) (cmMul N (cmStar (cmVar N 0)) (cmStar (cmStar (cmVar N (2 * N * N))))) i j :=
    pair_eq e.1 e.2
  rw [e2, ev_cmMul, ev_cmMul]
  refine qMul_ext N _ _ _ _ (fun a k ha hk => ?_) (fun k b hk hb => ?_) i j hi hj
  · rw [ev_cmStar, ev_cmStar]
    show ((evCM _ (cmVar N 0) k a).1, ratR.neg (evCM _ (cmVar N 0) k a).2) =
      ((evCM ρ (cmVar N (2 * N * N)) k a).1, ratR.neg (evCM ρ (cmVar N (2 * N * N)) k a).2)
    rw [sw_X N ρ k a hk ha]
  · rw [ev_cmStar]
    show ((evCM _ (cmStar (cmVar N (2 * N * N))) b k).1, ratR.neg (evCM _ (cmStar (cmVar N (2 * N * N))) b k).2) = _
    rw [ev_cmStar]
    show ((evCM _ (cmVar N (2 * N * N)) k b).1, ratR.neg (ratR.neg (evCM _ (cmVar N (2 * N * N)) k b).2)) = _
    rw [neg_neg', sw_Y N ρ k b hk hb]
    all_goals rfl

/-- **the exchange of the links carries q(Y*X) to p(Y*X), q = p ∘ *** -/
theorem swap_eval (N : Nat) (ρ : Nat → Q) (p : MP) :
    evP ρ (HaarSwap.swapP (2 * N * N)
        (atM N (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0)) (atM N (cmStar (cmVar N 0)) p))) =
      evP ρ (atM N (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0)) p) := by
  rw [HaarSwap.ev_swapP]
  show evP _ (subst (sMat N _) (subst (sMat N (cmStar (cmVar N 0))) p)) = evP ρ (subst (sMat N _) p)
  rw [evP_subst, evP_subst, evP_subst]
  refine evP_ext (fun w => ?_) p
  refine SMatLook.look_ext N _ _ _ _ (fun i j hi hj => ?_) w
  have hE := star_entry N ρ i j hi hj
  have hre : evP (fun v => evP (fun v => ρ (HaarSwap.sw (2 * N * N) v))
        (sMat N (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0)) v)) ((cmStar (cmVar N 0)) i j).1 =
      evP (fun v => ρ (HaarSwap.sw (2 * N * N) v))
        ((cmStar (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0))) i j).1 := by
    show evP _ (mpV (0 + 2 * (j * N + i))) = _
    rw [evP_V, Nat.zero_add, SMatLook.look_re N _ j i hj hi]
    all_goals rfl
  have him : evP (fun v => evP (fun v => ρ (HaarSwap.sw (2 * N * N) v))
        (sMat N (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0)) v)) ((cmStar (cmVar N 0)) i j).2 =
      evP (fun v => ρ (HaarSwap.sw (2 * N * N) v))
        ((cmStar (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0))) i j).2 := by
    show evP _ (mpNeg (mpV (0 + 2 * (j * N + i) + 1))) = evP _ (mpNeg _)
    rw [evP_neg, evP_neg, evP_V, Nat.zero_add, SMatLook.look_im N _ j i hj hi]
  exact ⟨hre.trans (congrArg Prod.fst hE), him.trans (congrArg Prod.snd hE)⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the Haar integral of a gauge group is invariant under U ↦ U*** -/
theorem haar_star (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (p : MP) (hp : OnlyX G.N p) :
    h (atM G.N (cmStar (cmVar G.N 0)) p) = h p := by
  rw [← LeftStar.left_star G h hh hgrp hOX _ (only_star G.N p), ← LeftStar.left_star G h hh hgrp hOX p hp,
    ← HaarSwap.integN2_swap G h]
  exact integN_peq G h hh 2 _ _ (fun ρ => swap_eval G.N ρ p)

end

end HaarStar

#print axioms HaarStar.vl_look
#print axioms HaarStar.only_star
#print axioms HaarStar.sw_X
#print axioms HaarStar.sw_Y
#print axioms HaarStar.star_entry
#print axioms HaarStar.swap_eval
#print axioms HaarStar.haar_star
