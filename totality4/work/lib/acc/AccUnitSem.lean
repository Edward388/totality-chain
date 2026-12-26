/-
  lib/acc/AccUnitSem.lean — T46 shared library, P vs NP cell 5' (round 1290, unit route for W66, semantic part).
  SatU psi us v c: units (d, e) are switched independently; switching unit (d, e) adds d to the number of small gates
  on and e to the count of ones, large gates do not change (big-gate neutral units, AccOddUnit), and on every one of
  the 2^|us| states the top psi (number on mod 6) equals the second count bit b2t (count).
  unit_sem: eleven units with count steps e = 1 mod 4 give a contradiction (reduction to AccSymLSem.symL with no
  large-gate term). A unit with odd step 3 mod 4 becomes 1 mod 4 by starting from its other state.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymLSem
namespace LibAccUnitSem
open LibMod (md md_lt md_add)
open LibAccFull1Chk (b2t)
open LibAccSymLSem (Sat3 symL)
open LibAccIndep6Sem (six_pos AllLt)

def SatU (psi : Nat → Bool) : List (Nat × Nat) → Nat → Nat → Prop
  | [], v, c => psi (md 6 v) = b2t c
  | u :: us, v, c => SatU psi us v c ∧ SatU psi us (v + u.1) (c + u.2)

def AllE1 : List (Nat × Nat) → Prop
  | [] => True
  | u :: us => md 4 u.2 = 1 ∧ AllE1 us

def dsU : List (Nat × Nat) → List Nat
  | [] => []
  | u :: us => md 6 u.1 :: dsU us

theorem four_pos : 0 < 4 := Nat.succ_pos 3

theorem len_dsU : ∀ us : List (Nat × Nat), (dsU us).length = us.length
  | [] => rfl
  | _ :: us => congrArg Nat.succ (len_dsU us)

theorem lt_dsU : ∀ us : List (Nat × Nat), AllLt (dsU us)
  | [] => trivial
  | u :: us => ⟨md_lt six_pos u.1, lt_dsU us⟩

theorem b2t_congr (c c' : Nat) (h : md 4 c' = md 4 c) : b2t c' = b2t c := by
  unfold b2t
  rw [LibNatMod.mod_eq_md four_pos, LibNatMod.mod_eq_md four_pos, h]

theorem add_congr (n : Nat) (hn : 0 < n) (a a' b b' : Nat) (ha : md n a' = md n a) (hb : md n b' = md n b) :
    md n (a' + b') = md n (a + b) := by
  rw [md_add hn, ha, hb, ← md_add hn]

/-- SatU only sees v mod 6 and c mod 4. -/
theorem satU_congr (psi : Nat → Bool) : ∀ (us : List (Nat × Nat)) (v c v' c' : Nat), md 6 v' = md 6 v → md 4 c' = md 4 c →
    SatU psi us v c → SatU psi us v' c'
  | [], v, c, v', c', hv, hc, h => by
    show psi (md 6 v') = b2t c'
    rw [hv, b2t_congr c c' hc]; exact h
  | u :: us, v, c, v', c', hv, hc, h =>
    ⟨satU_congr psi us v c v' c' hv hc h.1,
     satU_congr psi us (v + u.1) (c + u.2) (v' + u.1) (c' + u.2)
       (add_congr 6 six_pos _ _ _ _ hv rfl) (add_congr 4 four_pos _ _ _ _ hc rfl) h.2⟩

theorem md6_md (a : Nat) : md 6 (md 6 a) = md 6 a := LibMod.md_md six_pos a

theorem toSat3 (psi : Nat → Bool) : ∀ (us : List (Nat × Nat)) (v c : Nat), AllE1 us → SatU psi us v c →
    Sat3 (fun _ => 0) psi (dsU us) v c
  | [], v, c, _, h => h
  | u :: us, v, c, he, h => by
    refine ⟨toSat3 psi us v c he.2 h.1, toSat3 psi us (v + md 6 u.1) (c + 1) he.2 ?_⟩
    refine satU_congr psi us (v + u.1) (c + u.2) _ _ (add_congr 6 six_pos _ _ _ _ rfl (md6_md u.1))
      (add_congr 4 four_pos _ _ _ _ rfl ?_) h.2
    rw [he.1]; rfl

/-- **unit_sem.** Eleven independent big-gate neutral units with count steps 1 mod 4: no top reading the number of
    gates on mod 6 computes the second count bit on all their states. -/
theorem unit_sem (psi : Nat → Bool) (us : List (Nat × Nat)) (hl : us.length = 11) (he : AllE1 us) (v c : Nat)
    (h : SatU psi us v c) : False :=
  symL (fun _ => 0) (fun _ => rfl) psi (dsU us) (by rw [len_dsU]; exact hl) (lt_dsU us) v c (toSat3 psi us v c he h)

end LibAccUnitSem

#print axioms LibAccUnitSem.four_pos
#print axioms LibAccUnitSem.len_dsU
#print axioms LibAccUnitSem.lt_dsU
#print axioms LibAccUnitSem.b2t_congr
#print axioms LibAccUnitSem.add_congr
#print axioms LibAccUnitSem.satU_congr
#print axioms LibAccUnitSem.md6_md
#print axioms LibAccUnitSem.toSat3
#print axioms LibAccUnitSem.unit_sem
