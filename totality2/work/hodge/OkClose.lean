/-
  hodge/OkClose.lean — HODGE goal HC-T3c-3g3b2 (the entry conditions of hodge/PullCloseR at close points): if every
  derivative sigma.der b (b < d) is uniformly continuous on the simplex (as in IsSmooth), there is one B >= 0 such
  that for every e > 0 some delta' > 0 works for all pairs of points: if t, t' are delta'-close then from some index
  on, for every coordinate j and every b < d, Ok B (e + e) holds for the j-th coordinates of der b at t and t'.
  B is a common bound (hodge/UnifBd, hodge/GridBd.fin_B), delta' a common modulus (hodge/FinDelta.fin_delta), and the
  index is common to the finitely many pairs (j, b) with j <= N (hodge/FinN); coordinates beyond N are zero.
    nthD_out          an index beyond the list gives the default
    gbd_zero, ok_zero the zero coordinate
    close_mono        CloseL is monotone in delta
    pairs, mem_pairs  the finitely many pairs (j, b)
    ok_close          the statement
  Lean 4 core plus hodge/FinDelta, hodge/UnifBd, hodge/FinN, hodge/GDet. Proofs by hand.
-/
import hodge.FinDelta
import hodge.UnifBd
import hodge.FinN
import hodge.GDet

namespace OkClose
open Open.HodgeF LibRat Open.RQ LibRing GBd GridBd FinDelta

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nthD_out {α : Type} (d : α) : ∀ (l : List α) (i : Nat), l.length ≤ i → nthD l i d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => nthD_out d l i (Nat.le_of_succ_le_succ h)

theorem gbd_zero (L : Q) (hL : ratPos.nn L) : GBd gzero L :=
  ⟨⟨nn_eq _ L (by show A L (N ratR.zero) = L; lib_ring) hL, nn_eq _ L (by show A L ratR.zero = L; lib_ring) hL⟩,
   ⟨nn_eq _ L (by show A L (N ratR.zero) = L; lib_ring) hL, nn_eq _ L (by show A L ratR.zero = L; lib_ring) hL⟩⟩

theorem ok_zero (B δ : Q) (hB : ratPos.nn B) (hδ : ratPos.nn δ) : GDet.Ok B δ gzero gzero :=
  ⟨gbd_zero B hB, gbd_zero B hB,
   ⟨⟨nn_eq _ δ (by show A δ (N (A ratR.zero (N ratR.zero))) = δ; lib_ring) hδ,
     nn_eq _ δ (by show A δ (A ratR.zero (N ratR.zero)) = δ; lib_ring) hδ⟩,
    ⟨nn_eq _ δ (by show A δ (N (A ratR.zero (N ratR.zero))) = δ; lib_ring) hδ,
     nn_eq _ δ (by show A δ (A ratR.zero (N ratR.zero)) = δ; lib_ring) hδ⟩⟩⟩

/-- **CloseL is monotone in delta.** -/
theorem close_mono (s t : List Q) (δ δ' : Q) (h : ratPos.nn (A δ (N δ'))) (hc : CloseL s t δ') : CloseL s t δ :=
  fun i hi => QLe.le_of_nn_sub (nn_eq _ (A (A δ (N δ')) (A δ' (N (absQ (subQ (nthD s i zeroQ) (nthD t i zeroQ)))))) (by
    show A δ (N (absQ (subQ (nthD s i zeroQ) (nthD t i zeroQ)))) = _
    generalize absQ (subQ (nthD s i zeroQ) (nthD t i zeroQ)) = a
    lib_ring) (ratPos.nn_add _ _ h (QLe.nn_sub_of_le (hc i hi))))

/-- The pairs (j, b) with j < N + 1 and b < d. -/
def pairs (Nn d : Nat) : List (Nat × Nat) := GridIdx.lb (GridIdx.rng d) (fun b => (GridIdx.rng (Nn + 1)).map (fun j => (j, b)))

theorem mem_pairs (Nn d j b : Nat) (hj : j < Nn + 1) (hb : b < d) : (j, b) ∈ pairs Nn d :=
  GridIdx.mem_lb _ b (j, b) (GridIdx.mem_map' (fun j => (j, b)) j _ (GridIdx.mem_rng (Nn + 1) j hj)) _
    (GridIdx.mem_rng d b hb)

/-- **The entry conditions at close points, from some index on.** -/
theorem ok_close (σ : SSimplex) (Nn : Nat) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b)) :
    ∃ B, ratPos.nn B ∧ ∀ e, PosQ e → ∃ δ', PosQ δ' ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' →
      ∃ n0, ∀ n, n0 ≤ n → ∀ j b, b < σ.d →
        GDet.Ok B (A e e) (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t') j zeroC n) := by
  obtain ⟨B, hB, hall⟩ := fin_B (fun b B => b < σ.d → ∀ t, InSimplex σ.d t → ∀ i, i < (σ.der b t).length →
      EvBd (nthD (σ.der b t) i zeroC) B)
    (fun _ B B' hB h p hb t ht i hi => ev_mono _ B B' hB h (p hb t ht i hi)) (GridIdx.rng σ.d)
    (fun b _ => match Nat.decLt b σ.d with
      | isTrue hb =>
        match UnifBd.unif_bd σ.d Nn (σ.der b) (hder b hb) with
        | ⟨B, hB, hb'⟩ => ⟨B, hB, fun _ => hb'⟩
      | isFalse hb => ⟨ratR.zero, ratPos.nn_zero, fun h => absurd h hb⟩)
  refine ⟨B, hB, fun e he => ?_⟩
  have hen := CauchyBr.nn_of_posQ e he
  obtain ⟨δ', hδ', hdel⟩ := fin_delta (fun b δ => b < σ.d → ∀ t t', InSimplex σ.d t → InSimplex σ.d t' →
      CloseL t t' δ → VDist (σ.der b t) (σ.der b t') e)
    (fun _ δ δ' hδ' h p hb t t' ht ht' hc => p hb t t' ht ht' (close_mono t t' δ δ' h hc)) (GridIdx.rng σ.d)
    (fun b _ => match Nat.decLt b σ.d with
      | isTrue hb =>
        match (hder b hb).2 e he with
        | ⟨δ, hδ, hc⟩ => ⟨δ, hδ, fun _ => hc⟩
      | isFalse hb => ⟨oneQ, TriangWLPO.pos1, fun h => absurd h hb⟩)
  refine ⟨δ', hδ', fun t t' ht ht' hc => ?_⟩
  have hb_of : ∀ b, b < σ.d → b ∈ GridIdx.rng σ.d := fun b hb => GridIdx.mem_rng σ.d b hb
  obtain ⟨n0, hn0⟩ := FinN.fin_N (fun (x : Nat × Nat) n => x.2 < σ.d → GDet.Ok B (A e e)
      (nthD (σ.der x.2 t) x.1 zeroC n) (nthD (σ.der x.2 t') x.1 zeroC n)) (pairs Nn σ.d) (fun x _ => by
    obtain ⟨j, b⟩ := x
    match Nat.decLt b σ.d with
    | isFalse hb => exact ⟨0, fun _ _ h => absurd h hb⟩
    | isTrue hb =>
      have hl : (σ.der b t).length = Nn + 1 := ((hder b hb).1 t ht).1
      have hl' : (σ.der b t').length = Nn + 1 := ((hder b hb).1 t' ht').1
      match Nat.decLt j (Nn + 1) with
      | isFalse hj =>
        refine ⟨0, fun n _ _ => ?_⟩
        show GDet.Ok B (A e e) (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t') j zeroC n)
        rw [nthD_out zeroC (σ.der b t) j (by rw [hl]; exact Nat.ge_of_not_lt hj),
          nthD_out zeroC (σ.der b t') j (by rw [hl']; exact Nat.ge_of_not_lt hj)]
        exact ok_zero B (A e e) hB (ratPos.nn_add _ _ hen hen)
      | isTrue hj =>
        obtain ⟨K1, hK1⟩ := ev_gbd _ B hB (hall b (hb_of b hb) hb t ht j (by rw [hl]; exact hj))
        obtain ⟨K2, hK2⟩ := ev_gbd _ B hB (hall b (hb_of b hb) hb t' ht' j (by rw [hl']; exact hj))
        obtain ⟨K3, hK3⟩ := dist_gbd _ _ e he ((hdel b (hb_of b hb) hb t t' ht ht' hc).2 j (by rw [hl]; exact hj))
        exact ⟨K1 + K2 + K3, fun n hn _ => ⟨hK1 n (Nat.le_trans (Nat.le_trans (Nat.le_add_right K1 K2)
            (Nat.le_add_right (K1 + K2) K3)) hn),
          hK2 n (Nat.le_trans (Nat.le_trans (Nat.le_add_left K2 K1) (Nat.le_add_right (K1 + K2) K3)) hn),
          hK3 n (Nat.le_trans (Nat.le_add_left K3 (K1 + K2)) hn)⟩⟩)
  refine ⟨n0, fun n hn j b hb => ?_⟩
  have hl : (σ.der b t).length = Nn + 1 := ((hder b hb).1 t ht).1
  have hl' : (σ.der b t').length = Nn + 1 := ((hder b hb).1 t' ht').1
  match Nat.decLt j (Nn + 1) with
  | isTrue hj => exact hn0 (j, b) (mem_pairs Nn σ.d j b hj hb) n hn hb
  | isFalse hj =>
    rw [nthD_out zeroC (σ.der b t) j (by rw [hl]; exact Nat.ge_of_not_lt hj),
      nthD_out zeroC (σ.der b t') j (by rw [hl']; exact Nat.ge_of_not_lt hj)]
    exact ok_zero B (A e e) hB (ratPos.nn_add _ _ hen hen)

end OkClose

#print axioms OkClose.nthD_out
#print axioms OkClose.gbd_zero
#print axioms OkClose.ok_zero
#print axioms OkClose.close_mono
#print axioms OkClose.pairs
#print axioms OkClose.mem_pairs
#print axioms OkClose.ok_close
