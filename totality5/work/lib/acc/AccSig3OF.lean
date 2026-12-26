/-
  lib/acc/AccSig3OF.lean — T46 shared library, P vs NP cell 5' (round 48a, wall W5 for Sig3Lang, every shape): Sig3Lang
  has no oracle formula (AccMagLocal.OF, any depth and shape, any oracle) of small fan-in and small leaf count. A
  projection ρ (target bit = constant or input bit) is substituted into a formula leaf by leaf (subst: var j becomes
  var p, the empty AND or the empty OR), which keeps the value (ev_subst), adds at most one level of depth (ok_subst),
  never adds leaves (lv_subst) and keeps the root cost (top_subst). With the co-ED template of AccSig3Bin and one
  negation the result computes ED, so AccNechOF.nech_depth gives
      w·K·(K + 1) ≤ (W + 1)·(D + 1)·leaves(g) + top(g)·(K + 1)        (sig3_no_local_of)
  for every oracle formula g of fan-in ≤ W and depth ≤ D deciding Sig3Lang at the template length.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3NoLocal
import lib.acc.AccNechOF

namespace LibAccSig3OF
open Found.Pnp815 LibAccMagLocal LibAccNechED LibAccBinCnf LibAccSatLb LibAccSig3Bin LibAccNechOF

def litOF : Bool ⊕ Nat → OF
  | .inl true => .andG .nil
  | .inl false => .orG .nil
  | .inr p => .var p

mutual
def subst (ρ : Nat → Bool ⊕ Nat) : OF → OF
  | .var j => litOF (ρ j)
  | .neg f => .neg (subst ρ f)
  | .andG l => .andG (substL ρ l)
  | .orG l => .orG (substL ρ l)
  | .modG m l => .modG m (substL ρ l)
  | .orc l => .orc (substL ρ l)
def substL (ρ : Nat → Bool ⊕ Nat) : OFL → OFL
  | .nil => .nil
  | .cons f l => .cons (subst ρ f) (substL ρ l)
end

theorem ev_lit (O : List Bool → Bool) (x : Nat → Bool) (s : Bool ⊕ Nat) : evO O x (litOF s) = fillB x s := by
  match s with
  | .inl true => rfl
  | .inl false => rfl
  | .inr _ => rfl

mutual
theorem ev_subst (O : List Bool → Bool) (ρ : Nat → Bool ⊕ Nat) (x : Nat → Bool) :
    ∀ g : OF, evO O x (subst ρ g) = evO O (fun j => fillB x (ρ j)) g
  | .var j => ev_lit O x (ρ j)
  | .neg f => by show (!evO O x (subst ρ f)) = (!evO O _ f); rw [ev_subst O ρ x f]
  | .andG l => (ev_substL O ρ x l).1
  | .orG l => (ev_substL O ρ x l).2.1
  | .modG m l => by
    show (match cntO O x m (substL ρ l) with | 0 => false | _ + 1 => true) =
      (match cntO O _ m l with | 0 => false | _ + 1 => true)
    rw [(ev_substL O ρ x l).2.2.1 m]
  | .orc l => by show O (valO O x (substL ρ l)) = O (valO O _ l); rw [(ev_substL O ρ x l).2.2.2]
theorem ev_substL (O : List Bool → Bool) (ρ : Nat → Bool ⊕ Nat) (x : Nat → Bool) : ∀ l : OFL,
    allO O x (substL ρ l) = allO O (fun j => fillB x (ρ j)) l ∧
    anyO O x (substL ρ l) = anyO O (fun j => fillB x (ρ j)) l ∧
    (∀ m, cntO O x m (substL ρ l) = cntO O (fun j => fillB x (ρ j)) m l) ∧
    valO O x (substL ρ l) = valO O (fun j => fillB x (ρ j)) l
  | .nil => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l =>
    have hf := ev_subst O ρ x f
    have hl := ev_substL O ρ x l
    ⟨by show (evO O x (subst ρ f) && allO O x (substL ρ l)) = (evO O _ f && allO O _ l); rw [hf, hl.1],
     by show (evO O x (subst ρ f) || anyO O x (substL ρ l)) = (evO O _ f || anyO O _ l); rw [hf, hl.2.1],
     fun m => by
      show (match evO O x (subst ρ f) with | true => wrapM m (cntO O x m (substL ρ l) + 1) | false => cntO O x m (substL ρ l)) =
        (match evO O _ f with | true => wrapM m (cntO O _ m l + 1) | false => cntO O _ m l)
      rw [hf, hl.2.2.1 m],
     by show evO O x (subst ρ f) :: valO O x (substL ρ l) = evO O _ f :: valO O _ l; rw [hf, hl.2.2.2]⟩
end

theorem len_substL (ρ : Nat → Bool ⊕ Nat) : ∀ l : OFL, lenOL (substL ρ l) = lenOL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_substL ρ l)

theorem ok_lit (W D : Nat) (s : Bool ⊕ Nat) : okO W (D + 1) (litOF s) := by
  match s with
  | .inl true => exact ⟨Nat.zero_le W, trivial⟩
  | .inl false => exact ⟨Nat.zero_le W, trivial⟩
  | .inr _ => trivial

mutual
theorem ok_subst (ρ : Nat → Bool ⊕ Nat) (W : Nat) : ∀ (D : Nat) (g : OF), okO W D g → okO W (D + 1) (subst ρ g)
  | D, .var j, _ => ok_lit W D (ρ j)
  | D, .neg f, h => ok_subst ρ W D f h
  | D' + 1, .andG l, h => ⟨(len_substL ρ l).symm ▸ h.1, ok_substL ρ W D' l h.2⟩
  | D' + 1, .orG l, h => ⟨(len_substL ρ l).symm ▸ h.1, ok_substL ρ W D' l h.2⟩
  | D' + 1, .modG _ l, h => ⟨(len_substL ρ l).symm ▸ h.1, ok_substL ρ W D' l h.2⟩
  | D' + 1, .orc l, h => ⟨(len_substL ρ l).symm ▸ h.1, ok_substL ρ W D' l h.2⟩
  | 0, .andG _, h => False.elim h
  | 0, .orG _, h => False.elim h
  | 0, .modG _ _, h => False.elim h
  | 0, .orc _, h => False.elim h
theorem ok_substL (ρ : Nat → Bool ⊕ Nat) (W : Nat) : ∀ (D : Nat) (l : OFL), okL W D l → okL W (D + 1) (substL ρ l)
  | _, .nil, _ => trivial
  | D, .cons f l, h => ⟨ok_subst ρ W D f h.1, ok_substL ρ W D l h.2⟩
end

theorem lv_lit (s : Bool ⊕ Nat) : LibAccMagDnf2.lvO (litOF s) ≤ 1 := by
  match s with
  | .inl true => exact Nat.zero_le 1
  | .inl false => exact Nat.zero_le 1
  | .inr _ => exact Nat.le_refl 1

mutual
theorem lv_subst (ρ : Nat → Bool ⊕ Nat) : ∀ g : OF, LibAccMagDnf2.lvO (subst ρ g) ≤ LibAccMagDnf2.lvO g
  | .var j => lv_lit (ρ j)
  | .neg f => lv_subst ρ f
  | .andG l => lv_substL ρ l
  | .orG l => lv_substL ρ l
  | .modG _ l => lv_substL ρ l
  | .orc l => lv_substL ρ l
theorem lv_substL (ρ : Nat → Bool ⊕ Nat) : ∀ l : OFL, LibAccMagDnf2.lvOL (substL ρ l) ≤ LibAccMagDnf2.lvOL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (lv_subst ρ f) (lv_substL ρ l)
end

theorem top_lit (s : Bool ⊕ Nat) : top (litOF s) = 1 := by
  match s with
  | .inl true => rfl
  | .inl false => rfl
  | .inr _ => rfl

theorem top_subst (ρ : Nat → Bool ⊕ Nat) : ∀ g : OF, top (subst ρ g) = top g
  | .var j => top_lit (ρ j)
  | .neg f => top_subst ρ f
  | .andG _ => rfl
  | .orG _ => rfl
  | .modG _ l => len_substL ρ l
  | .orc l => len_substL ρ l

/-- **Sig3Lang has no oracle formula of small fan-in, depth and leaf count (any shape).** -/
theorem sig3_no_local_of (K w u W' : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (hW' : (K + 1) * (w + u) + 7 ≤ 2 ^ W') (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true)) (O : List Bool → Bool) (g : OF) (W D : Nat)
    (hok : okO W D g)
    (hg : ∀ y, evO O y g = L (rdF y (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length)) :
    w * K * (K + 1) ≤ (W + 1) * (D + 1) * LibAccMagDnf2.lvO g + top g * (K + 1) := by
  have h := nech_depth K w u hw hu O
    (.neg (subst (getT (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u))))) g)) W (D + 1)
    (ok_subst _ W D g hok)
    (fun x => by
      show (!evO O x (subst _ g)) = edB K (w + u) x
      rw [ev_subst, hg, LibAccSig3NoLocal.tmpl_coed K w u W' hw hW' L hL x]
      cases edB K (w + u) x <;> rfl)
  refine Nat.le_trans h (Nat.add_le_add ?_ (Nat.le_of_eq ?_))
  · exact Nat.mul_le_mul_left _ (lv_subst _ g)
  · show top (subst _ g) * (K + 1) = top g * (K + 1)
    rw [top_subst]

end LibAccSig3OF

#print axioms LibAccSig3OF.ev_lit
#print axioms LibAccSig3OF.ev_subst
#print axioms LibAccSig3OF.ev_substL
#print axioms LibAccSig3OF.len_substL
#print axioms LibAccSig3OF.ok_lit
#print axioms LibAccSig3OF.ok_subst
#print axioms LibAccSig3OF.ok_substL
#print axioms LibAccSig3OF.lv_lit
#print axioms LibAccSig3OF.lv_subst
#print axioms LibAccSig3OF.lv_substL
#print axioms LibAccSig3OF.top_lit
#print axioms LibAccSig3OF.top_subst
#print axioms LibAccSig3OF.sig3_no_local_of
