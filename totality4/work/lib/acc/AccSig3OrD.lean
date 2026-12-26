/-
  lib/acc/AccSig3OrD.lean — T46 shared library, P vs NP cell 5' (round 1072, Sigma_3-SAT is OR on a dense template).
  The template tOr W m K (header, then the shifted dense OR formula of AccSig3OrSat with the big clause's variable
  indices left free: tBig, restF) fills to encSig3 W (shiftF (fOr x W m K)) (fill_big, fill_tOr); the instance is well
  formed when 2 < 2^W and K + 1 <= 2^W (wf_big, wf_units, wf_or); so with the injective encoding and
  SAT = Sigma_3-SAT on shifted formulas, Sig3Lang (fill x tOr) holds exactly when one of the m W free bits is 1
  (sig3_or_iff). Each free bit is one template position, so the template is a projection.
    tBig, restF, tOr (definitions); fill_big, fill_tOr, wf_big, wf_units, wf_or, sig3_or_iff
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OrSat
namespace LibAccSig3OrD
set_option autoImplicit false
open LibAccCoEdCnf (Lit)
open LibAccMcsp (Mem mapB)
open LibAccBinCnf (fill cst encLitB encClB encCnfB fill_cst map_app)
open LibAccSig3Bin (Sig3Lang Sig3True WF encSig3 hdr shiftL shiftF enc_inj sat_sig3)
open LibAccIdxFill (vb blk tLitF fill_litF vb_lt len_blk)
open LibAccSig3OrSat (bigC unitsP fOr sat_or)

/-- template of the shifted big clause. -/
def tBig (W : Nat) : Nat → Nat → List (Bool ⊕ Nat)
  | _, 0 => [.inl false]
  | j0, m + 1 => .inl true :: (tLitF W true 2 j0 ++ tBig W (j0 + W) m)

theorem fill_big (x : Nat → Bool) (W : Nat) : ∀ m j0, fill x (tBig W j0 m) = encClB W (mapB shiftL (bigC x W j0 m))
  | 0, _ => rfl
  | m + 1, j0 => by
    show true :: fill x (tLitF W true 2 j0 ++ tBig W (j0 + W) m) =
      true :: (encLitB W (true, (0 + 2, vb (blk x j0 W))) ++ encClB W (mapB shiftL (bigC x W (j0 + W) m)))
    rw [fill, map_app, ← fill, ← fill, fill_litF, fill_big x W m (j0 + W)]

/-- the rest of the formula (constant). -/
def restF (K : Nat) : List (List Lit) := [(false, (0, 0))] :: unitsP 1 K

/-- **The dense OR template**: header, then the shifted formula with the big clause's indices free. -/
def tOr (W m K : Nat) : List (Bool ⊕ Nat) :=
  cst (hdr W) ++ (.inl true :: (tBig W 0 m ++ cst (encCnfB W (shiftF (restF K)))))

theorem fill_tOr (x : Nat → Bool) (W m K : Nat) : fill x (tOr W m K) = encSig3 W (shiftF (fOr x W m K)) := by
  show fill x (cst (hdr W) ++ (.inl true :: (tBig W 0 m ++ cst (encCnfB W (shiftF (restF K)))))) =
    hdr W ++ (true :: (encClB W (mapB shiftL (bigC x W 0 m)) ++ encCnfB W (shiftF (restF K))))
  rw [fill, map_app, ← fill, fill_cst]
  show hdr W ++ (true :: fill x (tBig W 0 m ++ cst _)) = _
  rw [fill, map_app, ← fill, ← fill, fill_cst, fill_big]

theorem wf_big (x : Nat → Bool) (W : Nat) (hW : 2 < 2 ^ W) : ∀ m j0 l, Mem l (mapB shiftL (bigC x W j0 m)) →
    l.2.1 < 2 ^ W ∧ l.2.2 < 2 ^ W
  | 0, _, _, h => absurd h id
  | m + 1, j0, l, h => by
    cases h with
    | inl e =>
      rw [e]
      refine ⟨hW, ?_⟩
      have q := vb_lt (blk x j0 W)
      rw [len_blk] at q
      exact q
    | inr h => exact wf_big x W hW m (j0 + W) l h

theorem wf_units (W K : Nat) (hK : K + 1 ≤ 2 ^ W) (hW : 2 < 2 ^ W) : ∀ c k0, k0 + c ≤ K + 1 → ∀ d, Mem d (shiftF (unitsP k0 c)) →
    ∀ l, Mem l d → l.2.1 < 2 ^ W ∧ l.2.2 < 2 ^ W
  | 0, _, _, _, h, _, _ => absurd h id
  | c + 1, k0, hc, d, h, l, hl => by
    cases h with
    | inl e =>
      rw [e] at hl
      cases hl with
      | inl e2 =>
        rw [e2]
        refine ⟨hW, Nat.lt_of_lt_of_le ?_ hK⟩
        show k0 < K + 1
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self k0) (Nat.succ_le_succ (Nat.le_add_right k0 c))) hc
      | inr h2 => exact absurd h2 id
    | inr h => exact wf_units W K hK hW c (k0 + 1) (by
        have e : k0 + 1 + c = k0 + (c + 1) := by lib_nat
        rw [e]; exact hc) d h l hl

/-- **The dense instance is well formed** (2 < 2^W, K + 1 <= 2^W). -/
theorem wf_or (x : Nat → Bool) (W m K : Nat) (hW : 2 < 2 ^ W) (hK : K + 1 ≤ 2 ^ W) : WF W (shiftF (fOr x W m K)) := by
  intro c hc l hl
  cases hc with
  | inl e => rw [e] at hl; exact wf_big x W hW m 0 l hl
  | inr hc =>
    cases hc with
    | inl e =>
      rw [e] at hl
      cases hl with
      | inl e2 => rw [e2]; exact ⟨hW, Nat.lt_of_lt_of_le (Nat.succ_pos K) hK⟩
      | inr h2 => exact absurd h2 id
    | inr hc => exact wf_units W K hK hW K 1 (by rw [Nat.add_comm]; exact Nat.le_refl _) c hc l hl

/-- **Sigma_3-SAT on the dense template is OR of the m W free bits.** -/
theorem sig3_or_iff (x : Nat → Bool) (W m K : Nat) (hW : 2 < 2 ^ W) (hK : K + 1 ≤ 2 ^ W) :
    (Sig3Lang (fill x (tOr W m K)) → ∃ j, j < m * W ∧ x j = true) ∧
    ((∃ j, j < m * W ∧ x j = true) → Sig3Lang (fill x (tOr W m K))) := by
  rw [fill_tOr]
  refine ⟨fun ⟨W', f', hwf, he, ht⟩ => ?_, fun h => ⟨W, _, wf_or x W m K hW hK, rfl, (sat_sig3 _).2 ((sat_or x W m K).2 h)⟩⟩
  have hi := enc_inj W W' _ f' (wf_or x W m K hW hK) hwf he
  rw [← hi.2] at ht
  exact (sat_or x W m K).1 ((sat_sig3 _).1 ht)

end LibAccSig3OrD

#print axioms LibAccSig3OrD.fill_big
#print axioms LibAccSig3OrD.fill_tOr
#print axioms LibAccSig3OrD.wf_big
#print axioms LibAccSig3OrD.wf_units
#print axioms LibAccSig3OrD.wf_or
#print axioms LibAccSig3OrD.sig3_or_iff
