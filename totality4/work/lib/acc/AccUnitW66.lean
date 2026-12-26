/-
  lib/acc/AccUnitW66.lean — T46 shared library, P vs NP cell 5' (round 1302, unit route for W66, the combined bound).
  w66_units: a depth-2 MOD_6 circuit (large gates L, k = |L|; small gates G, each reading at most D distinct inputs;
  top reads the number of gates on mod 6) computes the second count bit on n inputs. If an injective placement of
  m blocks of S (2k+1) inputs carries odd mod-2 zero-sum blocks for the large gates in every window, then for every t
  m (t + 1) <= (small-gate wires into the placed units) + 11 (t D + 2)(t + 1).
  Combines AccUnitFam.unit_family, AccUnitDeg.unit_count, AccUnitWire.sumDegU_le; fanU_of turns the fan-in bound
  into the per-gate unit bound through the duplicate-free list of unit positions (nodup_catU).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitFam
import lib.acc.AccUnitWire
namespace LibAccUnitW66
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (csum NotInL Nodup LtL)
open LibAccUnitCirc (Neut DL)
open LibAccUnitMk (Inj)
open LibAccUnitBlk (nthW)
open LibAccIndepGreedy (rd cnt AllP FanL sumDeg)
open LibAccUnitPick (zlB ups)
open LibAccUnitDeg (FanU unit_count)
open LibAccUnitWire (catU cnt_pos sumDegU_le)

theorem cnt_app (f : Nat → Bool) (b : List Nat) : ∀ a : List Nat, cnt f (a ++ b) = cnt f a + cnt f b
  | [] => (Nat.zero_add _).symm
  | q :: a => by
    show cond (f q) (cnt f (a ++ b) + 1) (cnt f (a ++ b)) = cond (f q) (cnt f a + 1) (cnt f a) + cnt f b
    rw [cnt_app f b a]; cases f q
    · rfl
    · show cnt f a + cnt f b + 1 = cnt f a + 1 + cnt f b; lib_nat

theorem cntU_le (ws : List Nat) (U : Nat → LibAccUnitCirc.Unit) :
    ∀ l : List Nat, cnt (fun q => !zlB ws (U q).1) l ≤ cnt (rd ws) (catU U l)
  | [] => Nat.le_refl 0
  | q :: l => by
    show cond (!zlB ws (U q).1) (cnt (fun q => !zlB ws (U q).1) l + 1) (cnt (fun q => !zlB ws (U q).1) l) ≤ cnt (rd ws) ((U q).1 ++ catU U l)
    rw [cnt_app]
    have ih := cntU_le ws U l
    cases e : zlB ws (U q).1
    · show cnt (fun q => !zlB ws (U q).1) l + 1 ≤ _
      rw [Nat.add_comm _ 1]; exact Nat.add_le_add (cnt_pos ws _ e) ih
    · show cnt (fun q => !zlB ws (U q).1) l ≤ _
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem fanU_of (D : Nat) (U : Nat → LibAccUnitCirc.Unit) (l : List Nat) :
    ∀ G : List (List Nat × Nat), FanL D (catU U l) G → FanU D U l G
  | [], _ => trivial
  | (ws, _) :: G, h => ⟨Nat.le_trans (cntU_le ws U l) h.1, fanU_of D U l G h.2⟩

theorem notin_app (e : Nat) (b : List Nat) : ∀ a : List Nat, NotInL e a → NotInL e b → NotInL e (a ++ b)
  | [], _, hb => hb
  | _ :: a, ha, hb => ⟨ha.1, notin_app e b a ha.2 hb⟩

theorem nodup_app (b : List Nat) (hb : Nodup b) : ∀ a : List Nat, Nodup a → DL b a → Nodup (a ++ b)
  | [], _, _ => hb
  | _ :: a, ha, hd => ⟨notin_app _ b a ha.1 hd.1, nodup_app b hb a ha.2 hd.2⟩

theorem dl_app (a b : List Nat) : ∀ ps : List Nat, DL a ps → DL b ps → DL (a ++ b) ps
  | [], _, _ => trivial
  | i :: ps, h1, h2 => ⟨notin_app i b a h1.1 h2.1, dl_app a b ps h1.2 h2.2⟩

theorem dl_catU (U : Nat → LibAccUnitCirc.Unit) (ps : List Nat) :
    ∀ l : List Nat, AllP (fun q => DL (U q).1 ps) l → DL (catU U l) ps
  | [], _ => dl_nil ps
  | _ :: l, h => dl_app _ _ ps h.1 (dl_catU U ps l h.2)
where
  dl_nil : ∀ ps : List Nat, DL [] ps
    | [] => trivial
    | _ :: ps => ⟨trivial, dl_nil ps⟩

theorem allP_ups (P : Nat → Prop) : ∀ m : Nat, (∀ j, j < m → P j) → AllP P (ups m)
  | 0, _ => trivial
  | m + 1, h => ⟨h m (Nat.lt_succ_self m), allP_ups P m (fun j hj => h j (Nat.lt_succ_of_lt hj))⟩

theorem nodup_catU (U : Nat → LibAccUnitCirc.Unit) (M : Nat) (hnd : ∀ j, j < M → Nodup (U j).1)
    (hdis : ∀ p q, p < M → q < M → p ≠ q → DL (U q).1 (U p).1) : ∀ m : Nat, m ≤ M → Nodup (catU U (ups m))
  | 0, _ => trivial
  | m + 1, h => by
    show Nodup ((U m).1 ++ catU U (ups m))
    refine nodup_app _ (nodup_catU U M hnd hdis m (Nat.le_of_succ_le h)) _ (hnd m h) ?_
    exact dl_catU U _ (ups m) (allP_ups _ m (fun j hj => hdis m j h (Nat.lt_trans hj h) (fun e => Nat.lt_irrefl j (e ▸ hj))))

/-- **w66_units.** -/
theorem w66_units (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m)) (hn : ∀ i, pos i < n)
    (bk : Nat → Nat → Nat → Nat) (hb : ∀ j C p, bk j C p ≤ 1)
    (h2 : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk j C p * wAt (nthW L t) (pos (S * (2 * L.length + 1) * j + (S * C + p)))) S) = 0)
    (hodd : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (sumN (bk j C) S) = 1) :
    ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  obtain ⟨U, hu, hdis⟩ := LibAccUnitFam.unit_family n L S m pos hinj hn bk hb h2 hodd
  have hnd := nodup_catU U m (fun j hj => (hu j hj).1) hdis m (Nat.le_refl m)
  refine ⟨catU U (ups m), hnd, lt_catU U m (fun j hj => (hu j hj).2.1) m (Nat.le_refl m), fun t => ?_⟩
  exact Nat.le_trans (unit_count n L G psi hc x hx U m D t hu hdis (fanU_of D U _ G (hfan _ hnd)))
    (Nat.add_le_add_right (sumDegU_le G U (ups m)) _)
where
  ltl_app (n : Nat) (b : List Nat) (hb : LtL n b) : ∀ a : List Nat, LtL n a → LtL n (a ++ b)
    | [], _ => hb
    | _ :: a, ha => ⟨ha.1, ltl_app n b hb a ha.2⟩
  lt_catU (U : Nat → LibAccUnitCirc.Unit) (M : Nat) (h : ∀ j, j < M → LtL n (U j).1) : ∀ m : Nat, m ≤ M → LtL n (catU U (ups m))
    | 0, _ => trivial
    | m + 1, hm => ltl_app n _ (lt_catU U M h m (Nat.le_of_succ_le hm)) _ (h m hm)

end LibAccUnitW66

#print axioms LibAccUnitW66.cnt_app
#print axioms LibAccUnitW66.cntU_le
#print axioms LibAccUnitW66.fanU_of
#print axioms LibAccUnitW66.notin_app
#print axioms LibAccUnitW66.nodup_app
#print axioms LibAccUnitW66.dl_app
#print axioms LibAccUnitW66.dl_catU
#print axioms LibAccUnitW66.allP_ups
#print axioms LibAccUnitW66.nodup_catU
#print axioms LibAccUnitW66.w66_units
