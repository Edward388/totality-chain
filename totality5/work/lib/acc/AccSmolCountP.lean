/-
  lib/acc/AccSmolCountP.lean — T46 shared library, P vs NP cell 5' (round 261, route (ii) for a general prime p):
  **Smolensky's counting theorem modulo an odd P = m + 1 = 2h − 1**, the P-analogue of AccSmolCount.smol_count. If a
  ±1-multilinear polynomial of shifted degree e agrees modulo P with the parity on a duplicate-free list S of inputs of
  length k, then for a + b ≥ k + 1, a ≤ D, e + b ≤ D + 1: |S| ≤ nm k D (smol_countP). Every value vector in
  {0, …, P−1}^|S| is read off a polynomial of shifted degree D via the parity split modulo P (AccSplitP), so
  P^|S| ≤ P^(nm k D) by the surjection count over allVp (AccAllVp).
    map_gSP, smol_countP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYCoefP
import lib.acc.AccSplitP
import lib.acc.AccSmolCount

namespace LibAccSmolCountP
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccSurjCount LibAccYCoef LibAccSmolCount LibAccFpDeg
  LibAccResidP LibAccAllVp LibAccYCoefP LibAccSplitP

theorem map_gSP (m : Nat) : ∀ (S : List (List Bool)) (v : List Nat), NdB S → v.length = S.length →
    (∀ a, a ∈ v → a < m + 1) → S.map (fun x => rp m (gS S v x)) = v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | s :: S, a :: v, hn, hl, h3 => by
    show rp m (gS (s :: S) (a :: v) s) :: S.map (fun x => rp m (gS (s :: S) (a :: v) x)) = a :: v
    have e0 : gS (s :: S) (a :: v) s = Int.ofNat a := by
      unfold gS; rw [beqB_refl s]
    rw [e0, map_congr_mem (fun x => rp m (gS (s :: S) (a :: v) x)) (fun x => rp m (gS S v x)) S
      (fun x hx => by
        show rp m (gS (s :: S) (a :: v) x) = rp m (gS S v x)
        rw [gS_ne s S a v x (fun e => hn.1 (e ▸ hx))]),
      map_gSP m S v hn.2 (Nat.succ.inj hl) (fun b hb => h3 b (List.Mem.tail _ hb))]
    rw [show rp m (Int.ofNat a) = a from rp_nat m (h3 a (List.Mem.head _))]

/-- **Smolensky's counting theorem modulo an odd P.** -/
theorem smol_countP (m : Nat) (hm : 1 ≤ m) (hO : Int) (hh : ((m + 1 : Nat) : Int) = 2 * hO - 1)
    (k a b e D : Nat) (hab : k + 1 ≤ a + b) (ha : a ≤ D) (hb : e + b ≤ D + 1)
    (P : YP k) (hP : DegZ k e P) (S : List (List Bool)) (hS : NdB S) (hl : ∀ x, x ∈ S → x.length = k)
    (hc : ∀ x, x ∈ S → CongM ((m + 1 : Nat) : Int) (evL k P x) (parL x)) : S.length ≤ nm k D := by
  have key : ∀ v, v ∈ allVp (m + 1) S.length → ∃ c, c ∈ allVp (m + 1) (nm k D) ∧
      S.map (fun x => rp m (evL k (mkR k D c).1 x)) = v := by
    intro v hv
    obtain ⟨A, B, hA, hB, hsp⟩ := splitP hO k a b hab (gS S v)
    obtain ⟨n1, e1⟩ := Nat.le.dest ha
    have d1 : DegZ k D A := by rw [← e1]; exact degZ_le k A a hA n1
    have d2 : DegZ k D (mulP k P B) := by
      match e, hP, hb with
      | 0, hP, _ => exact degZ_zr k _ (zr_mulL k P B hP) _
      | e' + 1, hP, hb =>
        have hb' : e' + b ≤ D := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.succ_add e' b).symm) hb)
        obtain ⟨n2, e2⟩ := Nat.le.dest hb'
        rw [← e2]
        exact degZ_le k _ _ (degZ_mul k e' b P B hP hB) n2
    have hQ : DegZ k D (addP k A (mulP k P B)) := degZ_add k D A _ d1 d2
    have mk := mkR_clP m k D _ [] hQ
    rw [appN_nil] at mk
    refine ⟨clP m k D (addP k A (mulP k P B)), clP_mem m k D _, ?_⟩
    rw [map_congr_mem (fun x => rp m (evL k (mkR k D (clP m k D (addP k A (mulP k P B)))).1 x)) (fun x => rp m (gS S v x)) S
      (fun x hx => by
        show rp m (evL k (mkR k D (clP m k D (addP k A (mulP k P B)))).1 x) = rp m (gS S v x)
        apply rp_eq
        refine cm_trans (ev_congPm m k _ _ x mk.2) ?_
        rw [ev_add, ev_mul]
        have hs := hsp x (hl x hx)
        rw [← hh] at hs
        exact cm_trans (cm_add (cm_refl _ _) (cm_mul (hc x hx) (cm_refl _ _))) hs)]
    exact map_gSP m S v hS (allVp_len _ _ v hv) (allVp_lt _ _ v hv)
  have hcnt := surj_count (fun c => S.map (fun x => rp m (evL k (mkR k D c).1 x))) (allVp (m + 1) (nm k D))
    (allVp (m + 1) S.length) (nd_allVp (m + 1) S.length) (fun v hv => match key v hv with | ⟨c, hcm, he⟩ => ⟨c, hcm, he⟩)
  rw [len_allVp, len_allVp] at hcnt
  exact powP_le (m + 1) (Nat.succ_le_succ hm) _ _ hcnt

end LibAccSmolCountP

#print axioms LibAccSmolCountP.map_gSP
#print axioms LibAccSmolCountP.smol_countP
