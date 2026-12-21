/-
  lib/acc/AccRenLB.lean — T46 shared library, P vs NP cell 5' (S5, GoodW route (a) cube counting, work/PNP_MAG.md 15:10):
  variable renaming in ACC0 formulas (found/Pnp815 AF). renA σ f replaces variable i by variable σ i; value, gate count
  szA, depth dpA and moduli bound ModLe are kept (ev_ren, sz_ren, dp_ren, mod_ren). Hence a lower bound for the renamed
  language L ∘ σ* (x ↦ L (x ∘ σ)) is a lower bound for L (lb_ren). A cube restriction is a renaming: free positions go to
  cube coordinates, positions fixed to 0 / 1 go to two extra coordinates held at false / true.
    renA, renL, ev_ren, sz_ren, dp_ren, mod_ren, lb_ren
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagGoodW

namespace LibAccRenLB
open Found.Pnp815 LibAccModelTr LibAccMagGoodW

mutual
def renA (σ : Nat → Nat) : AF → AF
  | .var i => .var (σ i)
  | .neg f => .neg (renA σ f)
  | .andG l => .andG (renL σ l)
  | .orG l => .orG (renL σ l)
  | .modG m l => .modG m (renL σ l)
def renL (σ : Nat → Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (renA σ f) (renL σ l)
end

mutual
theorem ev_ren (σ : Nat → Nat) (y : Nat → Bool) : ∀ f : AF, evA y (renA σ f) = evA (fun i => y (σ i)) f
  | .var _ => rfl
  | .neg f => by show (!evA y (renA σ f)) = !evA _ f; rw [ev_ren σ y f]
  | .andG l => all_ren σ y l
  | .orG l => any_ren σ y l
  | .modG m l => by
    show (match cntM y m (renL σ l) with | 0 => false | _ + 1 => true) =
      (match cntM (fun i => y (σ i)) m l with | 0 => false | _ + 1 => true)
    rw [cnt_ren σ y m l]
theorem all_ren (σ : Nat → Nat) (y : Nat → Bool) : ∀ l : AFL, allA y (renL σ l) = allA (fun i => y (σ i)) l
  | .nil => rfl
  | .cons f l => by show (evA y (renA σ f) && allA y (renL σ l)) = _; rw [ev_ren σ y f, all_ren σ y l]; rfl
theorem any_ren (σ : Nat → Nat) (y : Nat → Bool) : ∀ l : AFL, anyA y (renL σ l) = anyA (fun i => y (σ i)) l
  | .nil => rfl
  | .cons f l => by show (evA y (renA σ f) || anyA y (renL σ l)) = _; rw [ev_ren σ y f, any_ren σ y l]; rfl
theorem cnt_ren (σ : Nat → Nat) (y : Nat → Bool) (m : Nat) : ∀ l : AFL, cntM y m (renL σ l) = cntM (fun i => y (σ i)) m l
  | .nil => rfl
  | .cons f l => by
    show (match evA y (renA σ f) with | true => wrapM m (cntM y m (renL σ l) + 1) | false => cntM y m (renL σ l)) = _
    rw [ev_ren σ y f, cnt_ren σ y m l]; rfl
end

mutual
theorem sz_ren (σ : Nat → Nat) : ∀ f : AF, szA (renA σ f) = szA f
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_ren σ f)
  | .andG l => congrArg (· + 1) (szL_ren σ l)
  | .orG l => congrArg (· + 1) (szL_ren σ l)
  | .modG _ l => congrArg (· + 1) (szL_ren σ l)
theorem szL_ren (σ : Nat → Nat) : ∀ l : AFL, szL (renL σ l) = szL l
  | .nil => rfl
  | .cons f l => by show szA (renA σ f) + szL (renL σ l) = _; rw [sz_ren σ f, szL_ren σ l]; rfl
end

mutual
theorem dp_ren (σ : Nat → Nat) : ∀ f : AF, dpA (renA σ f) = dpA f
  | .var _ => rfl
  | .neg f => dp_ren σ f
  | .andG l => congrArg (· + 1) (dpL_ren σ l)
  | .orG l => congrArg (· + 1) (dpL_ren σ l)
  | .modG _ l => congrArg (· + 1) (dpL_ren σ l)
theorem dpL_ren (σ : Nat → Nat) : ∀ l : AFL, dpL (renL σ l) = dpL l
  | .nil => rfl
  | .cons f l => by show Nat.max (dpA (renA σ f)) (dpL (renL σ l)) = _; rw [dp_ren σ f, dpL_ren σ l]; rfl
end

mutual
theorem mod_ren (σ : Nat → Nat) (M : Nat) : ∀ f : AF, ModLe M f → ModLe M (renA σ f)
  | .var _, _ => trivial
  | .neg f, h => mod_ren σ M f h
  | .andG l, h => modL_ren σ M l h
  | .orG l, h => modL_ren σ M l h
  | .modG _ l, h => ⟨h.1, modL_ren σ M l h.2⟩
theorem modL_ren (σ : Nat → Nat) (M : Nat) : ∀ l : AFL, ModLeL M l → ModLeL M (renL σ l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mod_ren σ M f h.1, modL_ren σ M l h.2⟩
end

/-- **A lower bound for the renamed language is a lower bound for the language.** -/
theorem lb_ren (σ : Nat → Nat) (d M s : Nat) (L : (Nat → Bool) → Bool)
    (h : LBacc d M (fun y => L (fun i => y (σ i))) s) : LBacc d M L s := fun f hd hm hs =>
  match h (renA σ f) (by rw [dp_ren]; exact hd) (mod_ren σ M f hm) (by rw [sz_ren]; exact hs) with
  | ⟨y, hy⟩ => ⟨fun i => y (σ i), fun e => hy (by rw [ev_ren]; exact e)⟩

end LibAccRenLB

#print axioms LibAccRenLB.ev_ren
#print axioms LibAccRenLB.all_ren
#print axioms LibAccRenLB.any_ren
#print axioms LibAccRenLB.cnt_ren
#print axioms LibAccRenLB.sz_ren
#print axioms LibAccRenLB.szL_ren
#print axioms LibAccRenLB.dp_ren
#print axioms LibAccRenLB.dpL_ren
#print axioms LibAccRenLB.mod_ren
#print axioms LibAccRenLB.modL_ren
#print axioms LibAccRenLB.lb_ren
