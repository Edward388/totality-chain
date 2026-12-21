/-
  lib/acc/AccMagSelUp.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, last link attack (i)): re-choosing
  the target in selector form does not remove local upper bounds. shV shifts every variable (and every oracle wire)
  up by one; selV g = AND (x 0, shV g).
    ev_sh, sz_sh, lv_sh, dp_sh, mod_sh, oV_sh, wi_sh   the shift keeps value (on the shifted input), size, leaves,
                                                      depth, moduli and the number of oracle wires
    sel_up        UpLocVA H s lv d M w  ⇒  UpLocVA (selL H) (s + 1) (lv + 1) (d + 1) M w
  So the selector form of AccMagNotClosed (not restriction-closed) inherits every window-E local upper bound of H:
  attack (i) of the last link is blocked at this statement.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagNotClosed

namespace LibAccMagSelUp
open Found.Pnp815 LibAccMagLocal LibAccMagFix LibAccMagLocE LibAccMagNotClosed

def mapN (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | i :: is => f i :: mapN f is

theorem map_mapN (x : Nat → Bool) : ∀ is : List Nat, (mapN (· + 1) is).map x = is.map (fun i => x (i + 1))
  | [] => rfl
  | i :: is => congrArg (x (i + 1) :: ·) (map_mapN x is)

theorem mapN_app (f : Nat → Nat) : ∀ a b : List Nat, mapN f (a ++ b) = mapN f a ++ mapN f b
  | [], _ => rfl
  | i :: a, b => congrArg (f i :: ·) (mapN_app f a b)

theorem len_mapN (f : Nat → Nat) : ∀ a : List Nat, (mapN f a).length = a.length
  | [] => rfl
  | _ :: a => congrArg (· + 1) (len_mapN f a)

theorem app_nil' : ∀ a : List Nat, a ++ [] = a
  | [] => rfl
  | i :: a => congrArg (i :: ·) (app_nil' a)

mutual
def shV : OV → OV
  | .var i => .var (i + 1)
  | .neg f => .neg (shV f)
  | .andG l => .andG (shVL l)
  | .orG l => .orG (shVL l)
  | .modG m l => .modG m (shVL l)
  | .orcV is => .orcV (mapN (· + 1) is)
def shVL : OVL → OVL
  | .nil => .nil
  | .cons f l => .cons (shV f) (shVL l)
end

mutual
theorem ev_sh (O : List Bool → Bool) (x : Nat → Bool) : ∀ g : OV, evV O x (shV g) = evV O (fun i => x (i + 1)) g
  | .var _ => rfl
  | .neg f => by show (!evV O x (shV f)) = !evV O _ f; rw [ev_sh O x f]
  | .andG l => (evL_sh O x l).1
  | .orG l => (evL_sh O x l).2.1
  | .modG m l => by
    show (match cntV O x m (shVL l) with | 0 => false | _ + 1 => true) =
      (match cntV O (fun i => x (i + 1)) m l with | 0 => false | _ + 1 => true)
    rw [(evL_sh O x l).2.2 m]
  | .orcV is => by show O ((mapN (· + 1) is).map x) = O (is.map (fun i => x (i + 1))); rw [map_mapN]
theorem evL_sh (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : OVL,
    allV O x (shVL l) = allV O (fun i => x (i + 1)) l ∧ anyV O x (shVL l) = anyV O (fun i => x (i + 1)) l ∧
    ∀ m, cntV O x m (shVL l) = cntV O (fun i => x (i + 1)) m l
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ef := ev_sh O x f
    have el := evL_sh O x l
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evV O x (shV f) && allV O x (shVL l)) = (evV O _ f && allV O _ l); rw [ef, el.1]
    · show (evV O x (shV f) || anyV O x (shVL l)) = (evV O _ f || anyV O _ l); rw [ef, el.2.1]
    · show (match evV O x (shV f) with | true => wrapM m (cntV O x m (shVL l) + 1) | false => cntV O x m (shVL l)) =
        (match evV O _ f with | true => wrapM m (cntV O _ m l + 1) | false => cntV O _ m l)
      rw [ef, el.2.2 m]
end

mutual
theorem sz_sh : ∀ g : OV, szV (shV g) = szV g
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_sh f)
  | .andG l => congrArg (· + 1) (szL_sh l)
  | .orG l => congrArg (· + 1) (szL_sh l)
  | .modG _ l => congrArg (· + 1) (szL_sh l)
  | .orcV _ => rfl
theorem szL_sh : ∀ l : OVL, szVL (shVL l) = szVL l
  | .nil => rfl
  | .cons f l => by show szV (shV f) + szVL (shVL l) = szV f + szVL l; rw [sz_sh f, szL_sh l]
end

mutual
theorem lv_sh : ∀ g : OV, lvV (shV g) = lvV g
  | .var _ => rfl
  | .neg f => lv_sh f
  | .andG l => lvL_sh l
  | .orG l => lvL_sh l
  | .modG _ l => lvL_sh l
  | .orcV _ => rfl
theorem lvL_sh : ∀ l : OVL, lvVL (shVL l) = lvVL l
  | .nil => rfl
  | .cons f l => by show lvV (shV f) + lvVL (shVL l) = lvV f + lvVL l; rw [lv_sh f, lvL_sh l]
end

mutual
theorem dp_sh : ∀ g : OV, dpV (shV g) = dpV g
  | .var _ => rfl
  | .neg f => dp_sh f
  | .andG l => congrArg (· + 1) (dpL_sh l)
  | .orG l => congrArg (· + 1) (dpL_sh l)
  | .modG _ l => congrArg (· + 1) (dpL_sh l)
  | .orcV _ => rfl
theorem dpL_sh : ∀ l : OVL, dpVL (shVL l) = dpVL l
  | .nil => rfl
  | .cons f l => by show Nat.max (dpV (shV f)) (dpVL (shVL l)) = Nat.max (dpV f) (dpVL l); rw [dp_sh f, dpL_sh l]
end

mutual
theorem mod_sh (M : Nat) : ∀ g : OV, ModV M g → ModV M (shV g)
  | .var _, _ => True.intro
  | .neg f, h => mod_sh M f h
  | .andG l, h => modL_sh M l h
  | .orG l, h => modL_sh M l h
  | .modG _ l, h => ⟨h.1, modL_sh M l h.2⟩
  | .orcV _, _ => True.intro
theorem modL_sh (M : Nat) : ∀ l : OVL, ModVL M l → ModVL M (shVL l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_sh M f h.1, modL_sh M l h.2⟩
end

mutual
theorem oV_sh : ∀ g : OV, oV (shV g) = mapN (· + 1) (oV g)
  | .var _ => rfl
  | .neg f => oV_sh f
  | .andG l => oVL_sh l
  | .orG l => oVL_sh l
  | .modG _ l => oVL_sh l
  | .orcV _ => rfl
theorem oVL_sh : ∀ l : OVL, oVL (shVL l) = mapN (· + 1) (oVL l)
  | .nil => rfl
  | .cons f l => by
    show oV (shV f) ++ oVL (shVL l) = mapN (· + 1) (oV f ++ oVL l)
    rw [oV_sh f, oVL_sh l, mapN_app]
end

theorem wi_sh (g : OV) : wiV (shV g) = wiV g := by
  show (oV (shV g)).length = (oV g).length
  rw [oV_sh, len_mapN]

/-- the selector formula. -/
def selV (g : OV) : OV := .andG (.cons (.var 0) (.cons (shV g) .nil))

theorem and_true' (b : Bool) : (b && true) = b := by cases b <;> rfl

theorem le_max_l (a b : Nat) : a ≤ Nat.max a b := LibAccToLC.max_le_l a b

/-- **The selector form inherits local upper bounds.** -/
theorem sel_up (H : (Nat → Bool) → Bool) (s lv d M w : Nat) (h : UpLocVA H s lv d M w) :
    UpLocVA (selL H) (s + 1) (lv + 1) (d + 1) M w :=
  match h with
  | ⟨O, g, h1, h2, h3, h4, h5, h6⟩ => ⟨O, selV g,
      by show 0 + (szV (shV g) + 0) + 1 ≤ s + 1
         rw [sz_sh, Nat.add_zero, Nat.zero_add]; exact Nat.succ_le_succ h1,
      by show 1 + (lvV (shV g) + 0) ≤ lv + 1
         rw [lv_sh, Nat.add_zero, Nat.add_comm]; exact Nat.succ_le_succ h2,
      by show Nat.max 0 (Nat.max (dpV (shV g)) 0) + 1 ≤ d + 1
         rw [dp_sh]
         exact Nat.succ_le_succ (LibAccModelTr.max_le' (Nat.zero_le d) (LibAccModelTr.max_le' h3 (Nat.zero_le d))),
      ⟨True.intro, mod_sh M g h4, True.intro⟩,
      by show ([] ++ (oV (shV g) ++ [])).length ≤ w
         rw [app_nil']; exact Nat.le_trans (Nat.le_of_eq (wi_sh g)) h5,
      fun x => by
        show (x 0 && (evV O x (shV g) && true)) = (x 0 && H (fun i => x (i + 1)))
        rw [and_true', ev_sh, h6]⟩

end LibAccMagSelUp

#print axioms LibAccMagSelUp.map_mapN
#print axioms LibAccMagSelUp.mapN_app
#print axioms LibAccMagSelUp.len_mapN
#print axioms LibAccMagSelUp.app_nil'
#print axioms LibAccMagSelUp.ev_sh
#print axioms LibAccMagSelUp.evL_sh
#print axioms LibAccMagSelUp.sz_sh
#print axioms LibAccMagSelUp.szL_sh
#print axioms LibAccMagSelUp.lv_sh
#print axioms LibAccMagSelUp.lvL_sh
#print axioms LibAccMagSelUp.dp_sh
#print axioms LibAccMagSelUp.dpL_sh
#print axioms LibAccMagSelUp.mod_sh
#print axioms LibAccMagSelUp.modL_sh
#print axioms LibAccMagSelUp.oV_sh
#print axioms LibAccMagSelUp.oVL_sh
#print axioms LibAccMagSelUp.wi_sh
#print axioms LibAccMagSelUp.and_true'
#print axioms LibAccMagSelUp.le_max_l
#print axioms LibAccMagSelUp.sel_up
