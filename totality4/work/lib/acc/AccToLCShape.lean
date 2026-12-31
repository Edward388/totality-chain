/-
  lib/acc/AccToLCShape.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, statement S1 of window 5, corrected
  form): the shape part of layer_form for toLC (AccToLC). Width: the compiled slots number at most (r+1)·szA f, so each
  layer has at most n + (r+1)·szA f gates, when every MOD gate certificate has at most r pairs (true when its primes
  are distinct and all in ps). Fan-in: every gate reads at most max(F, r) wires, F the largest fan-in of f.
  LayerPrime: every modK gate sits in a layer l = (r+1)·h + i + 1 with i < r and is modK (ps[i] + 1) e with e ≤ E;
  so layers with (l-1) mod (r+1) = r carry no modK.
    AllSl, allSl_app        every slot of a block satisfies P
    width_F, layer_width_le width bound
    fanA, fanL, fanin_F     fan-in bound
    prime_F, layer_prime    LayerPrime and e ≤ E, slot and layer forms
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccToLC

namespace LibAccToLCShape
open Found.Pnp815 LibMod LibAccModM LibAccLayerC LibAccTimedSlots LibAccPrimeList LibAccToLC

/-- every slot of the block satisfies P. -/
def AllSl (P : Slot → Prop) (A : List Slot) : Prop := ∀ j, j < A.length → P (nthS A j)

theorem allSl_app (P : Slot → Prop) (A B : List Slot) (hA : AllSl P A) (hB : AllSl P B) : AllSl P (A ++ B) :=
  fun j hj => by
    match Nat.lt_or_ge j A.length with
    | Or.inl h => rw [nthS_app_l A B j h]; exact hA j h
    | Or.inr h =>
      match Nat.le.dest h with
      | ⟨i, hi⟩ =>
        have hi' : i < B.length := by rw [lenA, ← hi] at hj; exact Nat.lt_of_add_lt_add_left hj
        rw [← hi, nthS_app_r]; exact hB i hi'

theorem allSl_single (P : Slot → Prop) (s : Slot) (h : P s) : AllSl P [s] := fun j hj => by
  have j0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  rw [j0]; exact h

theorem allSl_nil (P : Slot → Prop) : AllSl P [] := fun _ hj => absurd hj (Nat.not_lt_zero _)

/-! ## Width. -/

theorem mul_succ' (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem mul_add' (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [← Nat.add_assoc, mul_succ', ih, mul_succ', Nat.add_assoc]

section
variable (R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat))

mutual
/-- **The compiled slots number at most (r+1)·szA f.** -/
theorem width_F : ∀ (f : AF) (off : Nat), ModsOK (fun m => nPieces (fac m) ≤ R) f →
    (compF R ps fac f off).1.length ≤ (R + 1) * szA f
  | .var _, _, _ => Nat.zero_le _
  | .neg f, off, h => Nat.le_trans (width_F f off h) (Nat.mul_le_mul_left _ (Nat.le_succ _))
  | .andG l, off, h => by
    show ((compL R ps fac l off).1 ++ [_]).length ≤ (R + 1) * (szL l + 1)
    rw [lenA, mul_succ']
    exact Nat.add_le_add (width_L l off h) (Nat.succ_le_succ (Nat.zero_le R))
  | .orG l, off, h => by
    show ((compL R ps fac l off).1 ++ [_]).length ≤ (R + 1) * (szL l + 1)
    rw [lenA, mul_succ']
    exact Nat.add_le_add (width_L l off h) (Nat.succ_le_succ (Nat.zero_le R))
  | .modG m l, off, h => by
    show ((compL R ps fac l off).1 ++ (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m) ++ [_])).length ≤
      (R + 1) * (szL l + 1)
    rw [lenA, lenA, len_pieces, mul_succ']
    exact Nat.add_le_add (width_L l off h.2) (Nat.succ_le_succ h.1)
theorem width_L : ∀ (l : AFL) (off : Nat), ModsOKL (fun m => nPieces (fac m) ≤ R) l →
    (compL R ps fac l off).1.length ≤ (R + 1) * szL l
  | .nil, _, _ => Nat.zero_le _
  | .cons f l, off, h => by
    show ((compF R ps fac f off).1 ++ (compL R ps fac l _).1).length ≤ (R + 1) * (szA f + szL l)
    rw [lenA, mul_add']
    exact Nat.add_le_add (width_F f off h.1) (width_L l _ h.2)
end

end

/-- **Each layer has at most n + (r+1)·szA f gates.** -/
theorem layer_width_le (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF)
    (h : ModsOK (fun m => nPieces (fac m) ≤ R) f) (l : Nat) :
    (layerOf (toSlots n R ps fac f) l).length ≤ n + (R + 1) * szA f := by
  rw [layer_width]; exact Nat.add_le_add_left (width_F R ps fac f n h) n

/-! ## Fan-in. -/

def lenL : AFL → Nat
  | .nil => 0
  | .cons _ l => lenL l + 1

mutual
/-- largest fan-in of the gates of a formula. -/
def fanA : AF → Nat
  | .var _ => 0
  | .neg f => fanA f
  | .andG l => Nat.max (lenL l) (fanL l)
  | .orG l => Nat.max (lenL l) (fanL l)
  | .modG _ l => Nat.max (lenL l) (fanL l)
def fanL : AFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (fanA f) (fanL l)
end

theorem len_pwires : ∀ (off c : Nat), (pwires off c).length = c
  | _, 0 => rfl
  | off, c + 1 => by show (pwires (off + 1) c).length + 1 = c + 1; rw [len_pwires (off + 1) c]

section
variable (R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat))

mutual
theorem wires_L : ∀ (l : AFL) (off : Nat), (compL R ps fac l off).2.length = lenL l
  | .nil, _ => rfl
  | .cons f l, off => by
    show ((compL R ps fac l _).2).length + 1 = lenL l + 1
    rw [wires_L l _]
end

theorem pieces_fan (h : Nat) (ws : List (Nat × Bool)) (B : Nat) (hw : ws.length ≤ B) :
    ∀ ks, AllSl (fun s => s.2.2.length ≤ B) (pieces R ps h ws ks)
  | [] => allSl_nil _
  | _ :: ks => fun j hj => by
    match j with
    | 0 => exact hw
    | j + 1 => exact pieces_fan h ws B hw ks j (Nat.lt_of_succ_lt_succ hj)

mutual
/-- **Every gate reads at most B wires, when B ≥ fan-in of f and B ≥ r.** -/
theorem fanin_F : ∀ (f : AF) (off B : Nat), fanA f ≤ B → R ≤ B → ModsOK (fun m => nPieces (fac m) ≤ R) f →
    AllSl (fun s => s.2.2.length ≤ B) (compF R ps fac f off).1
  | .var _, _, _, _, _, _ => allSl_nil _
  | .neg f, off, B, h1, h2, h3 => fanin_F f off B h1 h2 h3
  | .andG l, off, B, h1, h2, h3 => allSl_app _ _ _ (fanin_L l off B (Nat.le_trans (max_le_r _ _) h1) h2 h3)
      (allSl_single _ _ (by show (compL R ps fac l off).2.length ≤ B; rw [wires_L]; exact Nat.le_trans (max_le_l _ _) h1))
  | .orG l, off, B, h1, h2, h3 => allSl_app _ _ _ (fanin_L l off B (Nat.le_trans (max_le_r _ _) h1) h2 h3)
      (allSl_single _ _ (by show (compL R ps fac l off).2.length ≤ B; rw [wires_L]; exact Nat.le_trans (max_le_l _ _) h1))
  | .modG m l, off, B, h1, h2, h3 => allSl_app _ _ _ (fanin_L l off B (Nat.le_trans (max_le_r _ _) h1) h2 h3.2)
      (allSl_app _ _ _ (pieces_fan R ps _ _ B (by rw [wires_L]; exact Nat.le_trans (max_le_l _ _) h1) _)
        (allSl_single _ _ (by
          show (pwires (off + (compL R ps fac l off).1.length) (nPieces (fac m))).length ≤ B
          rw [len_pwires]; exact Nat.le_trans h3.1 h2)))
theorem fanin_L : ∀ (l : AFL) (off B : Nat), fanL l ≤ B → R ≤ B → ModsOKL (fun m => nPieces (fac m) ≤ R) l →
    AllSl (fun s => s.2.2.length ≤ B) (compL R ps fac l off).1
  | .nil, _, _, _, _, _ => allSl_nil _
  | .cons f l, off, B, h1, h2, h3 => allSl_app _ _ _ (fanin_F f off B (Nat.le_trans (max_le_l _ _) h1) h2 h3.1)
      (fanin_L l _ B (Nat.le_trans (max_le_r _ _) h1) h2 h3.2)
end

end

/-! ## LayerPrime and e ≤ E. -/

/-- a slot whose gate is modK p e computes in layer (r+1)·h + i + 1 with i < r, p = ps[i] + 1 and e ≤ E. -/
def PrimeOK (R : Nat) (ps : List Nat) (E : Nat) (s : Slot) : Prop :=
  ∀ p e, s.2.1 = GK.modK p e → ∃ h i, i < R ∧ s.1 = (R + 1) * h + i + 1 ∧ p = nthD ps i + 1 ∧ e ≤ E

theorem primeOK_notmod (R : Nat) (ps : List Nat) (E : Nat) (s : Slot) (h : ∀ p e, s.2.1 ≠ GK.modK p e) :
    PrimeOK R ps E s := fun p e he => absurd he (h p e)

theorem expLe_nth (E : Nat) : ∀ (ks : List (Nat × Nat)) (i : Nat), ExpLe E ks → i < nPieces ks → (nthP ks i).2 ≤ E
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => h.1
  | _ :: ks, i + 1, h, hi => expLe_nth E ks i h.2 (Nat.lt_of_succ_lt_succ hi)

theorem pieces_prime (R : Nat) (ps : List Nat) (E d : Nat) (ws : List (Nat × Bool)) (ks : List (Nat × Nat))
    (hR : ps.length ≤ R) (hs : SubB ps (facPs ks)) (he : ExpLe E ks) :
    AllSl (PrimeOK R ps E) (pieces R ps (d + 1) ws ks) := fun j hj p e hpe => by
  have hj' : j < nPieces ks := by rw [← len_pieces R ps (d + 1) ws ks]; exact hj
  rw [nthS_pieces R ps _ ws ks j hj'] at hpe ⊢
  have hm := subB_nth ps ks j hs hj'
  match nth_idxOf _ ps hm with
  | ⟨h1, h2⟩ =>
    have hpe' : (nthP ks j).1 + 1 = p ∧ (nthP ks j).2 = e := by
      cases hpe; exact ⟨rfl, rfl⟩
    refine ⟨d, idxOf (nthP ks j).1 ps, Nat.lt_of_lt_of_le h2 hR, rfl, ?_, ?_⟩
    · rw [← hpe'.1, h1]
    · rw [← hpe'.2]; exact expLe_nth E ks j he hj'

section
variable (R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (E : Nat) (hR : ps.length ≤ R)

set_option linter.unusedSectionVars false in
include hR in
mutual
theorem prime_F : ∀ (f : AF) (off : Nat), ModsOK (CertOK ps fac) f → ModsOK (fun m => ExpLe E (fac m)) f →
    AllSl (PrimeOK R ps E) (compF R ps fac f off).1
  | .var _, _, _, _ => allSl_nil _
  | .neg f, off, h1, h2 => prime_F f off h1 h2
  | .andG l, off, h1, h2 => allSl_app _ _ _ (prime_L l off h1 h2)
      (allSl_single _ _ (primeOK_notmod R ps E _ (fun _ _ h => GK.noConfusion h)))
  | .orG l, off, h1, h2 => allSl_app _ _ _ (prime_L l off h1 h2)
      (allSl_single _ _ (primeOK_notmod R ps E _ (fun _ _ h => GK.noConfusion h)))
  | .modG _ l, off, h1, h2 => allSl_app _ _ _ (prime_L l off h1.2 h2.2)
      (allSl_app _ _ _ (pieces_prime R ps E _ _ _ hR h1.1.1 h2.1)
        (allSl_single _ _ (primeOK_notmod R ps E _ (fun _ _ h => GK.noConfusion h))))
theorem prime_L : ∀ (l : AFL) (off : Nat), ModsOKL (CertOK ps fac) l → ModsOKL (fun m => ExpLe E (fac m)) l →
    AllSl (PrimeOK R ps E) (compL R ps fac l off).1
  | .nil, _, _, _ => allSl_nil _
  | .cons f l, off, h1, h2 => allSl_app _ _ _ (prime_F f off h1.1 h2.1) (prime_L l _ h1.2 h2.2)
end

end

theorem varSlots_prime (R : Nat) (ps : List Nat) (E : Nat) : ∀ n, AllSl (PrimeOK R ps E) (varSlots n)
  | 0 => allSl_nil _
  | n + 1 => allSl_app _ _ _ (varSlots_prime R ps E n)
      (allSl_single _ _ (primeOK_notmod R ps E _ (fun _ _ h => GK.noConfusion h)))

/-- **LayerPrime:** every modK gate of layer l of toLC is modK (ps[i] + 1) e with l = (r+1)·h + i + 1, i < r, e ≤ E. -/
theorem layer_prime (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (hR : ps.length ≤ R)
    (hc : ModsOK (CertOK ps fac) f) (l k p e : Nat) (hk : k < (toSlots n R ps fac f).length)
    (hg : (gateAt l k (nthS (toSlots n R ps fac f) k)).1 = GK.modK p e) :
    ∃ h i, i < R ∧ l = (R + 1) * h + i + 1 ∧ p = nthD ps i + 1 ∧ e ≤ maxEF fac f := by
  have hall : AllSl (PrimeOK R ps (maxEF fac f)) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (varSlots_prime R ps _ n) (prime_F R ps fac _ hR f n hc (mods_le_E fac f))
  unfold gateAt at hg
  revert hg
  cases hb : Nat.beq (nthS (toSlots n R ps fac f) k).1 l with
  | false => intro hg; exact GK.noConfusion hg
  | true =>
    intro hg
    match hall k hk p e hg with
    | ⟨h, i, h1, h2, h3, h4⟩ => exact ⟨h, i, h1, by rw [← beq_true hb, h2], h3, h4⟩

end LibAccToLCShape

#print axioms LibAccToLCShape.allSl_app
#print axioms LibAccToLCShape.mul_add'
#print axioms LibAccToLCShape.width_F
#print axioms LibAccToLCShape.layer_width_le
#print axioms LibAccToLCShape.wires_L
#print axioms LibAccToLCShape.fanin_F
#print axioms LibAccToLCShape.pieces_prime
#print axioms LibAccToLCShape.prime_F
#print axioms LibAccToLCShape.layer_prime

#print axioms LibAccToLCShape.allSl_single
#print axioms LibAccToLCShape.allSl_nil
#print axioms LibAccToLCShape.mul_succ'
#print axioms LibAccToLCShape.width_L
#print axioms LibAccToLCShape.len_pwires
#print axioms LibAccToLCShape.pieces_fan
#print axioms LibAccToLCShape.fanin_L
#print axioms LibAccToLCShape.primeOK_notmod
#print axioms LibAccToLCShape.expLe_nth
#print axioms LibAccToLCShape.prime_L
#print axioms LibAccToLCShape.varSlots_prime
