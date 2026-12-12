/-
  ns/Kuhn17.lean — T37 goal NS-CN1c-3 (doors on the top faces): under the Sperner condition S3 (x_p = M ⇒ label ≤ p),
  a door (b, p :: r, 0) fixed by the facet-neighbour map (b_p + 1 = M, its facet lies in x_p = M) of the
  configuration space of {0, …, M}^{m+1} has p = m: the facet must carry the label m, and all its labels are ≤ p.
    ble_le, ble_false_lt     Nat.ble by hand
    top_coord                b_p + 1 = M from the fixed-point test and the base bound
    top_dir                  p = m
  Lean 4 core plus ns/Kuhn16. Proofs by hand.
-/
import ns.Kuhn16

namespace Kuhn17
open Kuhn3 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10 Kuhn16

theorem ble_le : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem ble_false_lt : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false_lt a b h)

/-- **The base sits one below the top in direction p.** -/
theorem top_coord (M x : Nat) (h1 : Nat.blt x M = true) (h2 : Nat.blt (x + 1) M = false) : x + 1 = M :=
  Nat.le_antisymm (ble_le _ _ h1) (Nat.le_of_lt_succ (ble_false_lt _ _ h2))

/-- **A boundary door on a top face lies on the face of the last coordinate.** -/
theorem top_dir (M m : Nat) (ℓ : List Nat → Nat) (hS3 : ∀ v p, v.length = m + 1 → p < m + 1 → atN v p = M → ℓ v ≤ p)
    (b : List Nat) (p : Nat) (r : List Nat) (hv : Valid M (m + 1) (b, p :: r, 0))
    (hb : Nat.blt (atN b p + 1) M = false) (hd : isDoor (m + 1) ℓ (b, p :: r, 0)) : p = m := by
  have hp : p < m + 1 := lt_of_cnt p (m + 1) (by
    rw [← hv.2.2.1 p]
    exact cnt_pos_mem p (p :: r) (List.Mem.head r))
  have hpb : Nat.blt p b.length = true := head_in (m + 1) p b r hv.1 hv.2.2.1
  have hM : atN (incAt b p) p = M := by
    rw [at_inc b p hpb]
    exact top_coord M (atN b p) (hv.2.1 p) hb
  have hpr : ¬ p ∈ r := fun hm => by
    have h1 : cnt p (p :: r) = cnt p r + 1 := cnt_cons_t p p r (beq_self p)
    rw [hv.2.2.1 p, cnt_rngD_lt p (m + 1) hp] at h1
    have h2 := cnt_pos_mem p r hm
    rw [Nat.succ.inj h1.symm] at h2
    exact Nat.lt_irrefl 0 h2
  have hc := hd m (Nat.lt_succ_self m)
  have e := facet_labels ℓ (b, p :: r, 0)
  have hc' : cnt m ((facet (b, p :: r, 0)).map ℓ) = 1 := by
    rw [← e]
    exact hc
  have hf : facet (b, p :: r, 0) = vl (incAt b p) r := rfl
  rw [hf] at hc'
  obtain ⟨v, hvm, hlv⟩ := map_cnt_mem ℓ m _ (by rw [hc']; exact Nat.succ_pos 0)
  have hk : atN v p = M := by
    rw [coord_keep p r (incAt b p) hpr v hvm, hM]
  have hle : m ≤ p := by
    rw [← hlv]
    exact hS3 v p ((vl_len_b r (incAt b p) v hvm).trans ((len_inc b p).trans hv.1)) hp hk
  exact Nat.le_antisymm (Nat.le_of_lt_succ hp) hle

end Kuhn17

#print axioms Kuhn17.ble_le
#print axioms Kuhn17.ble_false_lt
#print axioms Kuhn17.top_coord
#print axioms Kuhn17.top_dir
