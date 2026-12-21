/-
  lib/acc/AccMagPlugSz.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, MMW19 skeleton): the size of
  plug h R of AccMagCor51 (every Q-query of the reduction R replaced by the formula h).
    sz_ren, lv_ren   renaming keeps size and leaves
    sz_plug          szO (plug h R) ≤ szV R · (szO h + 1)
    lv_plug          lvO (plug h R) ≤ lvV R + szV R · lvO h
    cor51_sz         a localized lower bound LBloc' Ld S d l, a local formula h for Q (fan-in ≤ l, depth ≤ d) and a
                     reduction R with szV R·(szO h + 1) + lvV R + szV R·lvO h ≤ S cannot all exist
  In MMW19 Thm 1.1 the reduction has size Õ(N·s^2) and the queries have length Õ(ℓ); with NP ⊆ ACC0 the formula h for
  Σ3SAT has size poly(ℓ); cor51_sz is the exact size condition the magnification argument checks.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagCor51

namespace LibAccMagPlugSz
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagFix LibAccMagCor51

mutual
def lvV : OV → Nat
  | .var _ => 1
  | .neg f => lvV f
  | .andG l => lvVL l
  | .orG l => lvVL l
  | .modG _ l => lvVL l
  | .orcV _ => 0
def lvVL : OVL → Nat
  | .nil => 0
  | .cons f l => lvV f + lvVL l
end

mutual
theorem sz_ren (ι : Nat → Nat) : ∀ g : OF, szO (renO ι g) = szO g
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_ren ι f)
  | .andG l => congrArg (· + 1) (szL_ren ι l)
  | .orG l => congrArg (· + 1) (szL_ren ι l)
  | .modG _ l => congrArg (· + 1) (szL_ren ι l)
  | .orc l => congrArg (· + 1) (szL_ren ι l)
theorem szL_ren (ι : Nat → Nat) : ∀ l : OFL, szOL (renL ι l) = szOL l
  | .nil => rfl
  | .cons f l => by show szO (renO ι f) + szOL (renL ι l) = szO f + szOL l; rw [sz_ren ι f, szL_ren ι l]
end

mutual
theorem lv_ren (ι : Nat → Nat) : ∀ g : OF, lvO (renO ι g) = lvO g
  | .var _ => rfl
  | .neg f => lv_ren ι f
  | .andG l => lvL_ren ι l
  | .orG l => lvL_ren ι l
  | .modG _ l => lvL_ren ι l
  | .orc l => lvL_ren ι l
theorem lvL_ren (ι : Nat → Nat) : ∀ l : OFL, lvOL (renL ι l) = lvOL l
  | .nil => rfl
  | .cons f l => by show lvO (renO ι f) + lvOL (renL ι l) = lvO f + lvOL l; rw [lv_ren ι f, lvL_ren ι l]
end

theorem ar_s (a s c : Nat) (hc : 1 ≤ c) (h : a ≤ s * c) : a + 1 ≤ (s + 1) * c :=
  Nat.le_trans (Nat.add_le_add h hc) (Nat.le_of_eq (by lib_nat))

theorem ar_add (a b s t c : Nat) (ha : a ≤ s * c) (hb : b ≤ t * c) : a + b ≤ (s + t) * c :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (by lib_nat))

mutual
theorem sz_plug (h : OF) : ∀ R : OV, szO (plug h R) ≤ szV R * (szO h + 1)
  | .var _ => Nat.zero_le _
  | .neg f => ar_s _ _ _ (Nat.le_add_left 1 _) (sz_plug h f)
  | .andG l => ar_s _ _ _ (Nat.le_add_left 1 _) (szL_plug h l)
  | .orG l => ar_s _ _ _ (Nat.le_add_left 1 _) (szL_plug h l)
  | .modG _ l => ar_s _ _ _ (Nat.le_add_left 1 _) (szL_plug h l)
  | .orcV is => by
    show szO (renO (getN is) h) ≤ 1 * (szO h + 1)
    rw [sz_ren, Nat.one_mul]; exact Nat.le_succ _
theorem szL_plug (h : OF) : ∀ l : OVL, szOL (plugL h l) ≤ szVL l * (szO h + 1)
  | .nil => Nat.zero_le _
  | .cons f l => ar_add _ _ _ _ _ (sz_plug h f) (szL_plug h l)
end

theorem ar_lv (a b c d s t L : Nat) (ha : a ≤ c + s * L) (hb : b ≤ d + t * L) : a + b ≤ (c + d) + (s + t) * L :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (by lib_nat))

theorem ar_lv1 (a c s L : Nat) (ha : a ≤ c + s * L) : a ≤ c + (s + 1) * L :=
  Nat.le_trans ha (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_succ s)) c)

mutual
theorem lv_plug (h : OF) : ∀ R : OV, lvO (plug h R) ≤ lvV R + szV R * lvO h
  | .var _ => Nat.le_add_right 1 _
  | .neg f => ar_lv1 _ _ _ _ (lv_plug h f)
  | .andG l => ar_lv1 _ _ _ _ (lvL_plug h l)
  | .orG l => ar_lv1 _ _ _ _ (lvL_plug h l)
  | .modG _ l => ar_lv1 _ _ _ _ (lvL_plug h l)
  | .orcV is => by
    show lvO (renO (getN is) h) ≤ 0 + 1 * lvO h
    rw [lv_ren, Nat.one_mul, Nat.zero_add]; exact Nat.le_refl _
theorem lvL_plug (h : OF) : ∀ l : OVL, lvOL (plugL h l) ≤ lvVL l + szVL l * lvO h
  | .nil => Nat.zero_le _
  | .cons f l => ar_lv _ _ _ _ _ _ _ (lv_plug h f) (lvL_plug h l)
end

/-- **cor51 with explicit sizes.** -/
theorem cor51_sz (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S d l : Nat) (hLB : LBloc' Ld S d l)
    (O : List Bool → Bool) (h : OF)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), evO O (fun j => x (getN is j)) h = Q (is.map x))
    (hfi : fiO h ≤ l) (hod : odO h ≤ d) (R : OV) (hR : ∀ x, evV Q x R = Ld x)
    (hS : szV R * (szO h + 1) + (lvV R + szV R * lvO h) ≤ S) : False :=
  cor51 Ld Q S d l hLB O h hQ hfi hod R hR (Nat.le_trans (Nat.add_le_add (sz_plug h R) (lv_plug h R)) hS)

end LibAccMagPlugSz

#print axioms LibAccMagPlugSz.sz_ren
#print axioms LibAccMagPlugSz.szL_ren
#print axioms LibAccMagPlugSz.lv_ren
#print axioms LibAccMagPlugSz.lvL_ren
#print axioms LibAccMagPlugSz.ar_s
#print axioms LibAccMagPlugSz.ar_add
#print axioms LibAccMagPlugSz.sz_plug
#print axioms LibAccMagPlugSz.szL_plug
#print axioms LibAccMagPlugSz.ar_lv
#print axioms LibAccMagPlugSz.ar_lv1
#print axioms LibAccMagPlugSz.lv_plug
#print axioms LibAccMagPlugSz.lvL_plug
#print axioms LibAccMagPlugSz.cor51_sz
