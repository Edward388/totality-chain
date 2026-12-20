/-
  hodge/RsumTol.lean — HODGE goal HC-T3c-3g4e9 (choosing the tolerance): for a family F k n of complex numbers
  (grid k, index n) with the two-grid bound of hodge/RsumTwo
      |F k1 n - F k2 n| <= (e K + C (1/k2) 2L) + (e K + C (1/k1) 2L)   from some n on, when 1/k1, 1/k2 <= delta(e),
  every tolerance t > 0 has a grid k0 > 0 such that any two grids k1, k2 >= k0 give |F k1 n - F k2 n| <= t from
  some n on: take e = t / (2K + 2), and k0 with delta k0 >= 1 and e k0 >= 2 C L (hodge/KPick.k_pick).
  Applied to the Riemann sums (rsum_tol): the Riemann sums of a form over a simplex are Cauchy along the grids.
    inv_le     B/k <= E for k >= n when E n >= B
    tol_pick   the statement for a family
    rsum_tol   the Riemann sums
  Lean 4 core plus hodge/RsumTwo, hodge/KPick, hodge/NegKernel, ns/PicardNext, ns/GridMap. Proofs by hand.
-/
import hodge.RsumTwo
import hodge.KPick
import hodge.NegKernel
import ns.PicardNext
import ns.GridMap

namespace RsumTol
open Open.HodgeF LibRat Open.RQ LibRing NSChain RatModel BdLip CornerCnt GBd RsumScale BandQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **B/k <= E for k >= n when E n >= B.** -/
theorem inv_le (E B : Q) (n k : Nat) (hE : ratPos.nn E) (hk : 0 < k) (hnk : n ≤ k)
    (h : ratPos.nn (A (M E (castN ratR n)) (N B))) : ratPos.nn (A E (N (M B (invQ (qN k))))) := by
  have hi := kinv k hk
  have hin := inv_nn k hk
  obtain ⟨j, hj⟩ := NegKernel.le_ex hnk
  rw [qN_cast, hj, GridMap.castN_add'] at hi hin
  rw [qN_cast, hj, GridMap.castN_add']
  generalize invQ (A (castN ratR n) (castN ratR j)) = i at hi hin ⊢
  have hd := GridMap.castN_nn j
  generalize castN ratR n = c at hi h ⊢
  generalize castN ratR j = d at hi hd ⊢
  have z : M E (A ratR.one (N (M (A c d) i))) = ratR.zero := by
    rw [hi]
    lib_ring
  exact ShiftSum.nn_eq _ (A (A (M i (A (M E c) (N B))) (M i (M E d))) (M E (A ratR.one (N (M (A c d) i))))) (by
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hin h) (ratPos.nn_mul _ _ hin (ratPos.nn_mul _ _ hE hd)))
      (ShiftSum.nn_eq _ ratR.zero z ratPos.nn_zero))

/-- **Choosing the tolerance for a family with the two-grid bound.** -/
theorem tol_pick (F : Nat → Nat → GQ) (L K C : Q) (hK : ratPos.nn K)
    (h : ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ k1 k2 : Nat, 0 < k1 → 0 < k2 →
      ratPos.nn (A δ (N (invQ (qN k1)))) → ratPos.nn (A δ (N (invQ (qN k2)))) →
      ∃ n0, ∀ n, n0 ≤ n →
        GBd (gsub (F k1 n) (F k2 n))
          (A (A (M e K) (M (M C (invQ (qN k2))) (A L L))) (A (M e K) (M (M C (invQ (qN k1))) (A L L))))) :
    ∀ t, PosQ t → ∃ k0, 0 < k0 ∧ ∀ k1 k2 : Nat, k0 ≤ k1 → k0 ≤ k2 →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (F k1 n) (F k2 n)) t := by
  intro t ht
  have htn := TriangPt0.nn_of_pos t ht
  have hDn : ratPos.nn (A ratR.one (M (A ratR.one ratR.one) K)) :=
    ratPos.nn_add _ _ P1OctBox.one_nn (ratPos.nn_mul _ _ (ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn) hK)
  have hDz := PicardNext.one_add_ne _ hDn
  have hDi : M (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) (invQ (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))))
      = ratR.one := mul_invQ _ hDz
  have hDp : ratPos.nn (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) := ratPos.nn_add _ _ P1OctBox.one_nn hDn
  generalize hx : invQ (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) = x at hDi
  have hxn : ratPos.nn x := by
    rw [← hx]
    exact ScaleBack.nn_inv' _ hDp
  have hen : ratPos.nn (M t x) := ratPos.nn_mul _ _ htn hxn
  have hez : M t x ≠ zeroQ := fun h0 => by
    apply QAbs.ne_of_pos t ht
    calc t = M t ratR.one := by lib_ring
      _ = M t (M (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) x) := by rw [hDi]
      _ = M (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) (M t x) := by lib_ring
      _ = M (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) ratR.zero := by
        rw [h0]
        all_goals rfl
      _ = ratR.zero := by lib_ring
  have he : PosQ (M t x) := QAbs.pos_of _ hen hez
  obtain ⟨δ, hδ, hR⟩ := h (M t x) he
  have hδn := TriangPt0.nn_of_pos δ hδ
  obtain ⟨n1, hn1⟩ := KPick.k_pick δ ratR.one hδn (QAbs.ne_of_pos δ hδ)
  obtain ⟨n2, hn2⟩ := KPick.k_pick (M t x) (M C (A L L)) hen hez
  refine ⟨n1 + n2 + 1, Nat.zero_lt_succ _, fun k1 k2 h1 h2 => ?_⟩
  have hk1 : 0 < k1 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h1
  have hk2 : 0 < k2 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h2
  have a1 : n1 ≤ n1 + n2 + 1 := Nat.le_trans (Nat.le_add_right n1 n2) (Nat.le_succ _)
  have a2 : n2 ≤ n1 + n2 + 1 := Nat.le_trans (Nat.le_add_left n2 n1) (Nat.le_succ _)
  have d1 := inv_le δ ratR.one n1 k1 hδn hk1 (Nat.le_trans a1 h1) hn1
  have d2 := inv_le δ ratR.one n1 k2 hδn hk2 (Nat.le_trans a1 h2) hn1
  have d1' : ratPos.nn (A δ (N (invQ (qN k1)))) := ShiftSum.nn_eq _ _ (by
      generalize invQ (qN k1) = i
      lib_ring) d1
  have d2' : ratPos.nn (A δ (N (invQ (qN k2)))) := ShiftSum.nn_eq _ _ (by
      generalize invQ (qN k2) = i
      lib_ring) d2
  have b1 := inv_le (M t x) (M C (A L L)) n2 k1 hen hk1 (Nat.le_trans a2 h1) hn2
  have b2 := inv_le (M t x) (M C (A L L)) n2 k2 hen hk2 (Nat.le_trans a2 h2) hn2
  obtain ⟨n0, hn0⟩ := hR k1 k2 hk1 hk2 d1' d2'
  refine ⟨n0, fun n hn => gbd_mono _ _ _ (hn0 n hn) ?_⟩
  have z : M t (A ratR.one (N (M (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) x))) = ratR.zero := by
    rw [hDi]
    lib_ring
  generalize invQ (qN k1) = i1 at b1 ⊢
  generalize invQ (qN k2) = i2 at b2 ⊢
  exact ShiftSum.nn_eq _ (A (A (A (M t x) (N (M (M C (A L L)) i2))) (A (M t x) (N (M (M C (A L L)) i1))))
      (M t (A ratR.one (N (M (A ratR.one (A ratR.one (M (A ratR.one ratR.one) K))) x))))) (by
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ b2 b1) (ShiftSum.nn_eq _ ratR.zero z ratPos.nn_zero))

/-- **The Riemann sums of a form over a simplex are Cauchy along the grids.** -/
theorem rsum_tol (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 →
      w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∀ t, PosQ t → ∃ k0, 0 < k0 ∧ ∀ k1 k2 : Nat, k0 ≤ k1 → k0 ≤ k2 →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (rsumS σ ω k1 n) (rsumS σ ω k2 n)) t := by
  obtain ⟨L, K, _, hK, hS⟩ := RsumTwo.rsum_two σ ω Nn e' hdim hd hm hder hco
  exact tol_pick (fun k n => rsumS σ ω k n) L K (castN ratR ((e' + 1) * (e' + 2) ^ e')) hK hS

end RsumTol

#print axioms RsumTol.inv_le
#print axioms RsumTol.tol_pick
#print axioms RsumTol.rsum_tol
