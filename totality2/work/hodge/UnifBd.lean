/-
  hodge/UnifBd.lean — HODGE goal HC-T3c-3g2g (a uniformly continuous map on the simplex is uniformly bounded): for
  UnifCont d N f there is one B >= 0 such that at every point t of the simplex every coordinate sequence of f t is
  eventually bounded by B (|f(t)_i(n)|^2 <= B^2 for n large; the index depends on t). With e = 1 in UnifCont take its
  delta, a grid step s = 1/(K + 1) <= delta (ns/RatArch.rat_arch), round t down to the grid point r (hodge/GridVec),
  which is one of the finitely many points of hodge/GridIdx.tuples, bounded by B0 (hodge/GridBd); then
  |f(t)_i(n)| <= |f(t)_i(n) - f(r)_i(n)| + |f(r)_i(n)| <= 2 + B0 for n large.
    step_le      1/(K + 1) <= delta for K with 1/delta <= K
    fold_ge, mem_le_sum, coord_le_one   a coordinate of a point of the simplex is in [0, 1]
    unif_bd      the statement
  Lean 4 core plus hodge/GridBd, hodge/CauchyBr, hodge/QAbs, ns/RatArch. Proofs by hand.
-/
import hodge.GridBd
import hodge.CauchyBr
import hodge.QAbs
import ns.RatArch

namespace UnifBd
open Open.HodgeF LibRat Open.RQ LibRing GridBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **1/(K + 1) <= delta when 1/delta <= K.** -/
theorem step_le (δ : Q) (hδ : PosQ δ) (K : Nat) (c : Q) (hc : ratPos.nn c) (ec : A (invQ δ) c = castN ratR K) :
    ratPos.nn (A δ (N (invQ (castN ratR (K + 1))))) := by
  have hd0 : M δ (invQ δ) = ratR.one := mul_invQ δ (QAbs.ne_of_pos δ hδ)
  have hk1 := CNParam.inv_one K
  have hsn := CNParam.iv_nn K
  have hdn := CauchyBr.nn_of_posQ δ hδ
  have e1 : castN ratR (K + 1) = A ratR.one (castN ratR K) := rfl
  rw [e1] at hk1 hsn ⊢
  rw [← ec] at hk1 hsn ⊢
  exact nn_eq _ (M (invQ (A ratR.one (A (invQ δ) c))) (M δ (A ratR.one c))) (by
      generalize invQ (A ratR.one (A (invQ δ) c)) = s at hk1 ⊢
      generalize invQ δ = v at hd0 hk1 ⊢
      calc A δ (N s)
          = A (M δ (M (A ratR.one (A v c)) s)) (N (M s (M δ v))) := by rw [hk1, hd0]; lib_ring
        _ = M s (M δ (A ratR.one c)) := by lib_ring)
    (ratPos.nn_mul _ _ hsn (ratPos.nn_mul _ _ hdn (ratPos.nn_add _ _ ex_one_nn hc)))

/-- **A fold of nonnegative terms grows past each term.** -/
theorem fold_ge : ∀ (t : List Q) (a : Q), (∀ y, y ∈ t → ratPos.nn y) →
    ratPos.nn (A (t.foldl addQ a) (N a)) ∧ ∀ x, x ∈ t → ratPos.nn (A (A (t.foldl addQ a) (N a)) (N x))
  | [], a, _ => ⟨nn_eq _ ratR.zero (by show A a (N a) = ratR.zero; lib_ring) ratPos.nn_zero, fun _ h => nomatch h⟩
  | y :: ys, a, h => by
    obtain ⟨h1, h2⟩ := fold_ge ys (A a y) (fun z hz => h z (List.Mem.tail _ hz))
    have hy := h y (List.Mem.head _)
    refine ⟨nn_eq _ (A (A (ys.foldl addQ (A a y)) (N (A a y))) y) (by
        show A (ys.foldl addQ (A a y)) (N a) = _
        generalize ys.foldl addQ (A a y) = F
        lib_ring) (ratPos.nn_add _ _ h1 hy), fun x hx => ?_⟩
    have eH : A (A (ys.foldl addQ (A a y)) (N a)) (N y) = A (ys.foldl addQ (A a y)) (N (A a y)) := by
      generalize ys.foldl addQ (A a y) = F
      lib_ring
    have eT : A (A (ys.foldl addQ (A a y)) (N a)) (N x)
        = A (A (A (ys.foldl addQ (A a y)) (N (A a y))) (N x)) y := by
      generalize ys.foldl addQ (A a y) = F
      lib_ring
    cases hx with
    | head => exact nn_eq _ _ eH h1
    | tail _ h' => exact nn_eq _ _ eT (ratPos.nn_add _ _ (h2 x h') hy)

/-- **A coordinate of a point of the simplex lies in [0, 1].** -/
theorem coord_le_one (d : Nat) (t : List Q) (ht : InSimplex d t) :
    ∀ x, x ∈ t → ratPos.nn x ∧ ratPos.nn (A ratR.one (N x)) := by
  have hnn : ∀ y, y ∈ t → ratPos.nn y := fun y hy =>
    nn_eq _ (subQ y zeroQ) (by show y = A y (N ratR.zero); lib_ring) (QLe.nn_sub_of_le (ht.2.1 y hy))
  intro x hx
  refine ⟨hnn x hx, ?_⟩
  have hs : ratPos.nn (A oneQ (N (sumQL t))) := QLe.nn_sub_of_le ht.2.2
  have hm := (fold_ge t zeroQ hnn).2 x hx
  exact nn_eq _ (A (A oneQ (N (sumQL t))) (A (A (sumQL t) (N zeroQ)) (N x))) (by
      show A ratR.one (N x) = A (A ratR.one (N (sumQL t))) (A (A (sumQL t) (N ratR.zero)) (N x))
      generalize sumQL t = S
      lib_ring) (ratPos.nn_add _ _ hs hm)

/-- **A uniformly continuous map on the simplex is uniformly bounded.** -/
theorem unif_bd (d n0 : Nat) (f : List Q → CVec) (hf : UnifCont d n0 f) :
    ∃ B, ratPos.nn B ∧ ∀ t, InSimplex d t → ∀ i, i < (f t).length → EvBd (nthD (f t) i zeroC) B := by
  obtain ⟨δ, hδ, hcl⟩ := hf.2 oneQ TriangWLPO.pos1
  obtain ⟨K, c, hc, ec⟩ := RatArch.rat_arch (invQ δ)
  have hsδ := step_le δ hδ K c hc ec
  have hsn := CNParam.iv_nn K
  obtain ⟨B0, hB0, hgrid⟩ := grid_bd d K (invQ (castN ratR (K + 1))) f (fun t ht => (hf.1 t ht).2)
  refine ⟨A (A ratR.one ratR.one) B0, ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) hB0,
    fun t ht i hi => ?_⟩
  obtain ⟨js, hrel, hjs⟩ := GridVec.round_vec K t (coord_le_one d t ht)
  have hr := GridVec.in_simplex_grid d _ hsn t js ht hrel
  have hmem : js ∈ GridIdx.tuples K d :=
    GridIdx.mem_tuples K d js ((GridVec.rel_len _ t js hrel).trans ht.1) hjs
  have hclose : CloseL t (GridVec.gridPt (invQ (castN ratR (K + 1))) js) δ := fun j hj =>
    QLe.le_of_nn_sub (nn_eq _ (A (A δ (N (invQ (castN ratR (K + 1)))))
        (A (invQ (castN ratR (K + 1))) (N (absQ (subQ (nthD t j zeroQ)
          (nthD (GridVec.gridPt (invQ (castN ratR (K + 1))) js) j zeroQ)))))) (by
        show A δ (N (absQ (subQ (nthD t j zeroQ) (nthD (GridVec.gridPt (invQ (castN ratR (K + 1))) js) j zeroQ)))) = _
        generalize absQ (subQ (nthD t j zeroQ) (nthD (GridVec.gridPt (invQ (castN ratR (K + 1))) js) j zeroQ)) = a
        generalize invQ (castN ratR (K + 1)) = s
        lib_ring)
      (ratPos.nn_add _ _ hsδ (QLe.nn_sub_of_le (GridVec.close_grid _ hsn t js hrel j hj))))
  have hv := hcl t _ ht hr hclose
  have hlen : i < (f (GridVec.gridPt (invQ (castN ratR (K + 1))) js)).length := by
    rw [← hv.1]
    exact hi
  obtain ⟨M1, hM1⟩ := hgrid js hmem hr i hlen
  obtain ⟨M2, hM2⟩ := hv.2 i hi oneQ TriangWLPO.pos1
  refine ⟨M1 + M2, fun n hn => ?_⟩
  have h1 := hM1 n (Nat.le_trans (Nat.le_add_right M1 M2) hn)
  have h2 : ratPos.nn (A (M (A ratR.one ratR.one) (A ratR.one ratR.one))
      (N (gnorm2 (gsub (nthD (f t) i zeroC n) (nthD (f (GridVec.gridPt (invQ (castN ratR (K + 1))) js)) i zeroC n))))) :=
    QLe.nn_sub_of_le (hM2 n (Nat.le_trans (Nat.le_add_left M2 M1) hn))
  have t3 := GTri.tri_sq _ _ (A ratR.one ratR.one) B0 (ratPos.nn_add _ _ ex_one_nn ex_one_nn) hB0 h2 h1
  rw [CauchyBd.sub_add] at t3
  exact t3

end UnifBd

#print axioms UnifBd.step_le
#print axioms UnifBd.fold_ge
#print axioms UnifBd.coord_le_one
#print axioms UnifBd.unif_bd
