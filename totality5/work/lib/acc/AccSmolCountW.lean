/-
  lib/acc/AccSmolCountW.lean — T46 shared library, P vs NP cell 5' (round 269, wall W37 attack (a)): **Smolensky's
  counting theorem for the ω-power target** modulo an odd P = m + 1 = 2h − 1. If ω·ω' ≡ 1 and (ω − 1)·u ≡ 1 (mod P) and
  a function Q of degree ≤ e agrees modulo P with W(x) = ω^{|x|} (AccSplitW.wL) on a duplicate-free list S of inputs of
  length k, then for a + b ≥ k + 1, a ≤ D + 1, e + b ≤ D + 1:  |S| ≤ nm k (D + 1)  (smol_countW). For ω = −1 this is
  AccSmolCountP; for ω of order q it is the counting step of the MOD_q lower bound.
    zeroD, degZ_toD, prodD, smol_countW
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSplitW
import lib.acc.AccSmolCountP

namespace LibAccSmolCountW
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccSurjCount LibAccYCoef LibAccSmolCount LibAccFpDeg
  LibAccFpGates LibAccResidP LibAccAllVp LibAccYCoefP LibAccSmolCountP LibAccSplitW

theorem zeroD {p : Int} {k : Nat} {f : List Bool → Int} (hf : ∀ x, x.length = k → CongM p (f x) 0) (D : Nat) :
    DegTp p k D f :=
  degTp_eqd (Nat.zero_add D) (degTp_mono (degTp_ext (fun x hx => cm_symm (hf x hx)) (degTp_const p k 0)) D)

theorem degZ_toD {p : Int} {k : Nat} {f : List Bool → Int} (D : Nat) : ∀ a, DegZp p k a f → a ≤ D + 1 → DegTp p k D f
  | 0, hf, _ => zeroD hf D
  | a + 1, hf, ha => by
    obtain ⟨n, e⟩ := Nat.le.dest (Nat.le_of_succ_le_succ ha)
    exact degTp_eqd e (degTp_mono hf n)

theorem prodD {p : Int} {k e : Nat} {Q B : List Bool → Int} (hQ : DegTp p k e Q) (D : Nat) :
    ∀ b, DegZp p k b B → e + b ≤ D + 1 → DegTp p k D (fun x => Q x * B x)
  | 0, hB, _ => zeroD (fun x hx => cm_mul0 (hB x hx)) D
  | b + 1, hB, hb => by
    have hb' : e + b ≤ D := Nat.le_of_succ_le_succ hb
    obtain ⟨n, en⟩ := Nat.le.dest hb'
    exact degTp_eqd en (degTp_mono (degTp_mul hQ hB) n)

/-- **Smolensky's counting theorem for the target ω^{|x|} modulo an odd P.** -/
theorem smol_countW (m : Nat) (hm : 1 ≤ m) (h : Int) (hh : ((m + 1 : Nat) : Int) = 2 * h - 1)
    (ω ω' u : Int) (hw : CongM (2 * h - 1) (ω * ω') 1) (hu : CongM (2 * h - 1) ((ω - 1) * u) 1)
    (k a b e D : Nat) (hab : k + 1 ≤ a + b) (ha : a ≤ D + 1) (hb : e + b ≤ D + 1)
    (Q : List Bool → Int) (hQ : DegTp (2 * h - 1) k e Q) (S : List (List Bool)) (hS : NdB S)
    (hl : ∀ x, x ∈ S → x.length = k) (hc : ∀ x, x ∈ S → CongM (2 * h - 1) (Q x) (wL ω x)) :
    S.length ≤ nm k (D + 1) := by
  have key : ∀ v, v ∈ allVp (m + 1) S.length → ∃ c, c ∈ allVp (m + 1) (nm k (D + 1)) ∧
      S.map (fun x => rp m (evL k (mkR k (D + 1) c).1 x)) = v := by
    intro v hv
    obtain ⟨A, B, hA, hB, hsp⟩ := splitW h ω ω' u hw hu k a b hab (gS S v)
    have hF : DegTp (2 * h - 1) k D (fun x => A x + Q x * B x) :=
      degTp_add (degZ_toD D a hA ha) (prodD hQ D b hB hb)
    obtain ⟨P, dP, cP⟩ := hF
    have mk := mkR_clP m k (D + 1) P [] dP
    rw [appN_nil] at mk
    refine ⟨clP m k (D + 1) P, clP_mem m k (D + 1) P, ?_⟩
    rw [map_congr_mem (fun x => rp m (evL k (mkR k (D + 1) (clP m k (D + 1) P)).1 x)) (fun x => rp m (gS S v x)) S
      (fun x hx => by
        show rp m (evL k (mkR k (D + 1) (clP m k (D + 1) P)).1 x) = rp m (gS S v x)
        apply rp_eq
        have e1 := ev_congPm m k _ _ x mk.2
        rw [hh] at e1
        rw [hh]
        have hxS := hx
        have hx := hl x hx
        refine cm_trans e1 (cm_trans (cP x hx) ?_)
        exact cm_trans (cm_add (cm_refl _ _) (cm_mul (hc x hxS) (cm_refl _ _))) (hsp x hx))]
    exact map_gSP m S v hS (allVp_len _ _ v hv) (allVp_lt _ _ v hv)
  have hcnt := surj_count (fun c => S.map (fun x => rp m (evL k (mkR k (D + 1) c).1 x))) (allVp (m + 1) (nm k (D + 1)))
    (allVp (m + 1) S.length) (nd_allVp (m + 1) S.length) (fun v hv => match key v hv with | ⟨c, hcm, he⟩ => ⟨c, hcm, he⟩)
  rw [len_allVp, len_allVp] at hcnt
  exact powP_le (m + 1) (Nat.succ_le_succ hm) _ _ hcnt

end LibAccSmolCountW

#print axioms LibAccSmolCountW.zeroD
#print axioms LibAccSmolCountW.degZ_toD
#print axioms LibAccSmolCountW.prodD
#print axioms LibAccSmolCountW.smol_countW
