/-
  lib/acc/AccMagPadGood.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, last link attack (ii) in the MMW
  window): a padded target is Good for free. If L reads only its first m input variables (the core of a padded
  language, m ≤ ℓ), one oracle gate on those m variables computes it: an oracle formula with size + leaves = m + 1,
  oracle depth 1 and fan-in m.
    lv_vars, od_vars       the m variables have m leaves and oracle depth 0
    pad_up                 JuntaG L m  ⇒  UpLoc' L (m + 1) 1 m
    pad_good               JuntaG L m, LB L T  ⇒  Good L (m + 1) 1 m T
    pad_goodW              a family of juntas with lower bounds T n at infinitely many lengths is GoodW
  So the helpful side of the last link holds for any padded hard language whose core length is at most the oracle
  fan-in (MMW: ℓ = N^(2/c), core m ≤ N^(2/c)); the lower bound for it does not localize (AccMagGood.good_noloc).
  The last link then moves to the reduction from the padded target to search-MCSP (AccMagRed / AccMagCor51).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagGood

namespace LibAccMagPadGood
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagUp LibAccMagLocW LibAccMagGood

theorem lv_vars : ∀ m o, lvOL (varsF o m) = m
  | 0, _ => rfl
  | m + 1, o => by show 1 + lvOL (varsF (o + 1) m) = m + 1; rw [lv_vars m (o + 1)]; exact Nat.add_comm 1 m

theorem od_vars : ∀ m o, odOL (varsF o m) = 0
  | 0, _ => rfl
  | m + 1, o => by show Nat.max 0 (odOL (varsF (o + 1) m)) = 0; rw [od_vars m (o + 1)]; rfl

/-- **A padded target is one oracle gate.** -/
theorem pad_up (L : (Nat → Bool) → Bool) (m : Nat) (hJ : JuntaG L m) : UpLoc' L (m + 1) 1 m :=
  match hJ with
  | ⟨G, hG⟩ => ⟨G, .orc (varsF 0 m),
      by show (szOL (varsF 0 m) + 1) + lvOL (varsF 0 m) ≤ m + 1
         rw [sz_vars, lv_vars, Nat.zero_add]; exact Nat.le_of_eq (Nat.add_comm 1 m),
      by show odOL (varsF 0 m) + 1 ≤ 1; rw [od_vars]; exact Nat.le_refl 1,
      by show Nat.max (lenOL (varsF 0 m)) (fiOL (varsF 0 m)) ≤ m; rw [len_vars, fi_vars]
         exact LibAccModelTr.max_le' (Nat.le_refl m) (Nat.zero_le m),
      fun x => by show G (valO G x (varsF 0 m)) = L x; rw [val_vars]; exact (hG x).symm⟩

theorem pad_good (L : (Nat → Bool) → Bool) (m T : Nat) (hJ : JuntaG L m) (hB : LB L T) : Good L (m + 1) 1 m T :=
  ⟨pad_up L m hJ, hB⟩

/-- **Padded hard families are on the helpful side.** -/
theorem pad_goodW (W : Nat → (Nat → Bool) → Bool) (m T : Nat → Nat) (hJ : ∀ n, JuntaG (W n) (m n))
    (hB : ∀ N, ∃ n, N ≤ n ∧ LB (W n) (T n)) : GoodW W (fun n => m n + 1) (fun _ => 1) m T :=
  fun N => match hB N with
  | ⟨n, hn, hb⟩ => ⟨n, hn, pad_good (W n) (m n) (T n) (hJ n) hb⟩

end LibAccMagPadGood

#print axioms LibAccMagPadGood.lv_vars
#print axioms LibAccMagPadGood.od_vars
#print axioms LibAccMagPadGood.pad_up
#print axioms LibAccMagPadGood.pad_good
#print axioms LibAccMagPadGood.pad_goodW
