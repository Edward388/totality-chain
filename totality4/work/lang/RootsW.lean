/-
  lang/RootsW — T49 (O3') assembly (2): **W ∈ ℤ[C_ℓ] with φ_(z^c)(W) = 0 in ℤ/p^k for c = 1..ℓ−1 is
  (M+1)·u + s·N** (ℓ = m + 3, z the Teichmüller root, M + 1 = p·k', (p·1)^n = 0 in ℤ/M).
    udist_b     UDist [z^(ℓ−1), …, z^1]                     (TeichUnits.diff_unit, bounded PtsDist)
    ptok        each z^a: (z^a)^ℓ = 1, z^a − 1 a unit, Σ_b castZ(W(b)) (z^a)^b = φ_(z^a)(W) = 0
    roots_w     ⇒ ∃ u, W(b) = (M + 1)·u(b) + W(ℓ − 1)     (RootsConst, WForm)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.TeichUnits
import lang.PtsDist
import lang.RootsConst
import lang.WForm
import lang.PhzSum

namespace RootsW

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing UnitRoots

variable (J M k' n m : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
  (z : Zp M) (hz : OrdMul.Ord (ring (J + 1)) (RedP2.red J M z) (m + 1 + 1 + 1))
  (hzl : pw (ring M) z (m + 1 + 1 + 1) = (ring M).one)

include hpr hk hPn hz in
theorem udist_b : ∀ t, t ≤ m + 1 + 1 → UDist (ring M) (PtsDist.pts (ring M) z t)
  | 0, _ => trivial
  | t + 1, ht => by
    refine ⟨fun s hs => ?_, udist_b t (Nat.le_trans (Nat.le_succ t) ht)⟩
    obtain ⟨a, h1, h2, h3⟩ := PtsDist.mem_pts (ring M) z t s hs
    rw [h3]
    exact TeichUnits.diff_unit J M k' _ m hpr hk hPn z hz a (t + 1) (Nat.lt_succ_of_le h2) (Nat.lt_succ_of_le ht)

include hpr hk hPn hz hzl in
theorem ptok (W : V Int (m + 1 + 1 + 1))
    (hW : ∀ c, 1 ≤ c → c ≤ m + 1 + 1 → CycEis.phz (ring M) (m + 1 + 1) (pw (ring M) z c) W = (ring M).zero) :
    ∀ t, t ≤ m + 1 + 1 →
      RootsConst.PtOK (ring M) (m + 1 + 1) (fun b => LibRing.castZ (ring M) (gt LibInt.intR (m + 1 + 1) W b))
        (PtsDist.pts (ring M) z t)
  | 0, _ => trivial
  | t + 1, ht => by
    refine ⟨⟨?_, ?_, ?_⟩, ptok W hW t (Nat.le_trans (Nat.le_succ t) ht)⟩
    · rw [SymProdZ.pw_pw]
      exact SymProdW.pw_mulE (ring M) z _ hzl (t + 1)
    · obtain ⟨w, hw⟩ := TeichUnits.diff_unit J M k' _ m hpr hk hPn z hz 0 (t + 1) (Nat.succ_pos t) (Nat.lt_succ_of_le ht)
      refine ⟨(ring M).neg w, ?_⟩
      calc (ring M).mul ((ring M).add (pw (ring M) z (t + 1)) ((ring M).neg (ring M).one)) ((ring M).neg w)
          = (ring M).mul ((ring M).add (pw (ring M) z 0) ((ring M).neg (pw (ring M) z (t + 1)))) w := by
            show _ = (ring M).mul ((ring M).add (ring M).one ((ring M).neg (pw (ring M) z (t + 1)))) w
            lib_ring
        _ = (ring M).one := hw
    · exact (PhzSum.phz_sum (ring M) (m + 1 + 1) (pw (ring M) z (t + 1)) W).symm.trans
        (hW (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) ht)

include hpr hk hPn hz hzl in
/-- **W = (M + 1)·u + W(ℓ − 1)·N** when φ_(z^c)(W) = 0 for all c. -/
theorem roots_w (W : V Int (m + 1 + 1 + 1))
    (hW : ∀ c, 1 ≤ c → c ≤ m + 1 + 1 → CycEis.phz (ring M) (m + 1 + 1) (pw (ring M) z c) W = (ring M).zero) :
    ∃ u : V Int (m + 1 + 1 + 1), ∀ b, gt LibInt.intR (m + 1 + 1) W b
      = Int.ofNat (M + 1) * gt LibInt.intR (m + 1 + 1) u b + gt LibInt.intR (m + 1 + 1) W (mk (m + 1 + 1) (m + 1 + 1)) := by
  apply WForm.w_form
  intro j hj
  cases Nat.lt_or_ge j (m + 1 + 1) with
  | inl hlt =>
    exact RootsConst.roots_const (ring M) (m + 1 + 1) (fun b => LibRing.castZ (ring M) (gt LibInt.intR (m + 1 + 1) W b)) (m + 1) rfl
      (PtsDist.pts (ring M) z (m + 1 + 1)) (PtsDist.len_pts (ring M) z _)
      (udist_b J M k' _ m hpr hk hPn z hz _ (Nat.le_refl _)) (ptok J M k' _ m hpr hk hPn z hz hzl W hW _ (Nat.le_refl _)) j hlt
  | inr hge =>
    have : j = m + 1 + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
    rw [this]

end RootsW

#print axioms RootsW.udist_b
#print axioms RootsW.ptok
#print axioms RootsW.roots_w
