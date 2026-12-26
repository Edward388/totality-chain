/-
  lib/acc/AccParSem.lean — T46 shared library, P vs NP cell 5' (round 1318, parity-tracking units, semantic part).
  SatP psi h0 h1 us v c: units (d, e) are switched independently; switching unit (d, e) adds d to the number of small
  gates on and e to the count of ones, and the large gates add h0 or h1 according to the parity of the count (units
  that are mod-3 neutral on the large gates and change their mod-2 part exactly by the count parity). On every state
  the top psi (number on mod 6) equals the second count bit.
  par_sem: eleven such units with count steps 1 mod 4 give a contradiction (reduction to AccSymLSem.symL, whose
  large-gate term only needs period 6; a parity function has period 2). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitSem
namespace LibAccParSem
open LibMod (md md_lt md_add)
open LibAccFull1Chk (b2t)
open LibAccSymLSem (Sat3 symL)
open LibAccIndep6Sem (six_pos AllLt)
open LibAccUnitSem (AllE1 dsU len_dsU lt_dsU b2t_congr add_congr md6_md four_pos)

theorem two_pos : 0 < 2 := Nat.succ_pos 1

/-- Large-gate contribution: h0 at even counts, h1 at odd counts. -/
def Hp (h0 h1 c : Nat) : Nat := cond (Nat.beq (md 2 c) 0) h0 h1

def SatP (psi : Nat → Bool) (h0 h1 : Nat) : List (Nat × Nat) → Nat → Nat → Prop
  | [], v, c => psi (md 6 (v + Hp h0 h1 c)) = b2t c
  | u :: us, v, c => SatP psi h0 h1 us v c ∧ SatP psi h0 h1 us (v + u.1) (c + u.2)

theorem md2_of_md4 (c : Nat) : md 2 c = md 2 (md 4 c) := by
  have s := LibMod.spec 4 c
  have e : c = md 4 c + 2 * (2 * LibMod.dv 4 c) := by
    refine s.trans ?_
    generalize LibMod.dv 4 c = q
    generalize md 4 c = r
    lib_nat
  exact (congrArg (md 2) e).trans (LibMod.md_add_mul two_pos _ _)

theorem hp_congr (h0 h1 c c' : Nat) (hc : md 4 c' = md 4 c) : Hp h0 h1 c' = Hp h0 h1 c := by
  unfold Hp; rw [md2_of_md4 c', hc, ← md2_of_md4 c]

theorem hp_6 (h0 h1 c : Nat) : Hp h0 h1 (c + 6) = Hp h0 h1 c := by
  unfold Hp; rw [show c + 6 = c + 2 * 3 from rfl, LibMod.md_add_mul two_pos]

theorem satP_congr (psi : Nat → Bool) (h0 h1 : Nat) : ∀ (us : List (Nat × Nat)) (v c v' c' : Nat),
    md 6 v' = md 6 v → md 4 c' = md 4 c → SatP psi h0 h1 us v c → SatP psi h0 h1 us v' c'
  | [], v, c, v', c', hv, hc, h => by
    show psi (md 6 (v' + Hp h0 h1 c')) = b2t c'
    rw [add_congr 6 six_pos _ _ _ _ hv (congrArg (md 6) (hp_congr h0 h1 c c' hc)), b2t_congr c c' hc]; exact h
  | u :: us, v, c, v', c', hv, hc, h =>
    ⟨satP_congr psi h0 h1 us v c v' c' hv hc h.1,
     satP_congr psi h0 h1 us (v + u.1) (c + u.2) (v' + u.1) (c' + u.2)
       (add_congr 6 six_pos _ _ _ _ hv rfl) (add_congr 4 four_pos _ _ _ _ hc rfl) h.2⟩

theorem toSat3P (psi : Nat → Bool) (h0 h1 : Nat) : ∀ (us : List (Nat × Nat)) (v c : Nat), AllE1 us →
    SatP psi h0 h1 us v c → Sat3 (Hp h0 h1) psi (dsU us) v c
  | [], _, _, _, h => h
  | u :: us, v, c, he, h => by
    refine ⟨toSat3P psi h0 h1 us v c he.2 h.1, toSat3P psi h0 h1 us (v + md 6 u.1) (c + 1) he.2 ?_⟩
    refine satP_congr psi h0 h1 us (v + u.1) (c + u.2) _ _ (add_congr 6 six_pos _ _ _ _ rfl (md6_md u.1))
      (add_congr 4 four_pos _ _ _ _ rfl ?_) h.2
    rw [he.1]; rfl

/-- **par_sem.** Eleven independent units with count steps 1 mod 4 whose large-gate effect depends only on the parity
    of the count: no top reading the number of gates on mod 6 computes the second count bit on all their states. -/
theorem par_sem (psi : Nat → Bool) (h0 h1 : Nat) (us : List (Nat × Nat)) (hl : us.length = 11) (he : AllE1 us)
    (v c : Nat) (h : SatP psi h0 h1 us v c) : False :=
  symL (Hp h0 h1) (hp_6 h0 h1) psi (dsU us) (by rw [len_dsU]; exact hl) (lt_dsU us) v c (toSat3P psi h0 h1 us v c he h)

end LibAccParSem

#print axioms LibAccParSem.two_pos
#print axioms LibAccParSem.md2_of_md4
#print axioms LibAccParSem.hp_congr
#print axioms LibAccParSem.hp_6
#print axioms LibAccParSem.satP_congr
#print axioms LibAccParSem.toSat3P
#print axioms LibAccParSem.par_sem
