/-
  hodge/FinDelta.lean — HODGE goal HC-T3c-3g3b1 (one modulus for finitely many maps, and componentwise bounds from
  squared ones): for a property P x delta that survives shrinking delta, finitely many positive moduli give one
  (their minimum, chosen by the order of Q); the eventual squared bounds of hodge/GridBd.EvBd and the closeness DistC
  give componentwise bounds GBd at large index (hodge/GNormBd.gbd_of_norm).
    min_pos      the smaller of two positive rationals
    fin_delta    one positive modulus for a finite list
    ev_gbd       EvBd z B gives GBd (z n) B for n large
    dist_gbd     DistC z w e gives GBd (z n - w n) (e + e) for n large
  Lean 4 core plus hodge/GridBd, hodge/GNormBd, hodge/CauchyBr. Proofs by hand.
-/
import hodge.GridBd
import hodge.GNormBd
import hodge.CauchyBr

namespace FinDelta
open Open.HodgeF LibRat Open.RQ LibRing GBd GridBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The smaller of two positive rationals.** -/
theorem min_pos (a b : Q) (ha : PosQ a) (hb : PosQ b) :
    ∃ c, PosQ c ∧ ratPos.nn (A a (N c)) ∧ ratPos.nn (A b (N c)) := by
  cases rat_total (A b (N a)) with
  | inl h => exact ⟨a, ha, nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero, h⟩
  | inr h =>
    exact ⟨b, hb, nn_eq _ (ratR.neg (A b (N a))) (by lib_ring) h, nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero⟩

/-- **One positive modulus for a finite list.** -/
theorem fin_delta {α : Type} (P : α → Q → Prop)
    (shrink : ∀ x δ δ', PosQ δ' → ratPos.nn (A δ (N δ')) → P x δ → P x δ') :
    ∀ l : List α, (∀ x, x ∈ l → ∃ δ, PosQ δ ∧ P x δ) → ∃ δ, PosQ δ ∧ ∀ x, x ∈ l → P x δ
  | [], _ => ⟨oneQ, TriangWLPO.pos1, fun _ h => nomatch h⟩
  | y :: ys, h => by
    obtain ⟨d1, hd1, p1⟩ := h y (List.Mem.head _)
    obtain ⟨d2, hd2, p2⟩ := fin_delta P shrink ys (fun x hx => h x (List.Mem.tail _ hx))
    obtain ⟨c, hc, c1, c2⟩ := min_pos d1 d2 hd1 hd2
    refine ⟨c, hc, fun x hx => ?_⟩
    cases hx with
    | head => exact shrink y d1 c hc c1 p1
    | tail _ h' => exact shrink x d2 c hc c2 (p2 x h')

/-- **EvBd z B gives GBd (z n) B for n large.** -/
theorem ev_gbd (z : CR) (B : Q) (hB : ratPos.nn B) (h : EvBd z B) : ∃ K, ∀ n, K ≤ n → GBd (z n) B := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun n hn => GNormBd.gbd_of_norm (z n) B hB (QLe.le_of_nn_sub (hK n hn))⟩

/-- **DistC z w e gives GBd (z n - w n) (e + e) for n large.** -/
theorem dist_gbd (z w : CR) (e : Q) (he : PosQ e) (h : DistC z w e) :
    ∃ K, ∀ n, K ≤ n → GBd (gsub (z n) (w n)) (A e e) := by
  obtain ⟨K, hK⟩ := h e he
  have hn := CauchyBr.nn_of_posQ e he
  exact ⟨K, fun n hn' => GNormBd.gbd_of_norm _ (A e e) (ratPos.nn_add _ _ hn hn) (hK n hn')⟩

end FinDelta

#print axioms FinDelta.min_pos
#print axioms FinDelta.fin_delta
#print axioms FinDelta.ev_gbd
#print axioms FinDelta.dist_gbd
