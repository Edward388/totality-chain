/-
  lib/acc/AccMagMMW.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): the logical skeleton of the
  McKay–Murray–Williams 2019 magnification argument for ACC0 with ordinary formulas. A reduction R (an OV formula of
  AccMagFix whose oracle gates are Q-queries, as in MMW19 Thm 1.1 with Q = Σ3SAT) and an ordinary ACC0 formula h for Q
  (what NP ⊆ ACC0 would give) combine to an ACC0 formula for the source language Ld; so a lower bound for Ld at that size
  excludes h.
    lv_emb, od_emb   embedding keeps leaves and has oracle depth 0
    lb_loc0          LB Ld S ⇒ LBloc' Ld S 0 0
    mag_skel         LB Ld S, h computes Q on every query, szV R·(szA h + 1) + lvV R + szV R·lvA h ≤ S  ⇒  False
    mag_skel_sz      the same with szA h ≤ s and lvA h ≤ s: szV R·(s + 1) + lvV R + szV R·s ≤ S  ⇒  no such h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagPlugSz
import lib.acc.AccCompose

namespace LibAccMagMMW
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagFix LibAccMagCor51 LibAccMagPlugSz

mutual
theorem lv_emb : ∀ f : AF, lvO (emb f) = LibAccCompose.lvA f
  | .var _ => rfl
  | .neg f => lv_emb f
  | .andG l => lvL_emb l
  | .orG l => lvL_emb l
  | .modG _ l => lvL_emb l
theorem lvL_emb : ∀ l : AFL, lvOL (embL l) = LibAccCompose.lvL l
  | .nil => rfl
  | .cons f l => by show lvO (emb f) + lvOL (embL l) = _ + _; rw [lv_emb f, lvL_emb l]
end

mutual
theorem od_emb : ∀ f : AF, odO (emb f) = 0
  | .var _ => rfl
  | .neg f => od_emb f
  | .andG l => odL_emb l
  | .orG l => odL_emb l
  | .modG _ l => odL_emb l
theorem odL_emb : ∀ l : AFL, odOL (embL l) = 0
  | .nil => rfl
  | .cons f l => by show Nat.max (odO (emb f)) (odOL (embL l)) = 0; rw [od_emb f, odL_emb l]; rfl
end

theorem lb_loc0 (Ld : (Nat → Bool) → Bool) (S : Nat) (h : LB Ld S) : LBloc' Ld S 0 0 :=
  loc_nested Ld S 0 0 (fun f hf => h f (Nat.le_trans hf (Nat.le_of_eq (Nat.one_mul S))))

/-- **Magnification skeleton (MMW19, ordinary ACC0 formula for the query problem).** -/
theorem mag_skel (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S : Nat) (hLB : LB Ld S) (h : AF)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), evA (fun j => x (getN is j)) h = Q (is.map x))
    (R : OV) (hR : ∀ x, evV Q x R = Ld x)
    (hS : szV R * (szA h + 1) + (lvV R + szV R * LibAccCompose.lvA h) ≤ S) : False :=
  cor51_sz Ld Q S 0 0 (lb_loc0 Ld S hLB) (fun _ => false) (emb h)
    (fun is x => (ev_emb _ _ h).trans (hQ is x)) (Nat.le_of_eq (fi_emb h)) (Nat.le_of_eq (od_emb h)) R hR
    (by rw [sz_emb, lv_emb]; exact hS)

theorem mag_skel_sz (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S s : Nat) (hLB : LB Ld S)
    (R : OV) (hR : ∀ x, evV Q x R = Ld x) (hS : szV R * (s + 1) + (lvV R + szV R * s) ≤ S)
    (h : AF) (hs : szA h ≤ s) (hl : LibAccCompose.lvA h ≤ s) :
    ¬ ∀ (is : List Nat) (x : Nat → Bool), evA (fun j => x (getN is j)) h = Q (is.map x) :=
  fun hQ => mag_skel Ld Q S hLB h hQ R hR (Nat.le_trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _)) hS)

end LibAccMagMMW

#print axioms LibAccMagMMW.lv_emb
#print axioms LibAccMagMMW.lvL_emb
#print axioms LibAccMagMMW.od_emb
#print axioms LibAccMagMMW.odL_emb
#print axioms LibAccMagMMW.lb_loc0
#print axioms LibAccMagMMW.mag_skel
#print axioms LibAccMagMMW.mag_skel_sz
