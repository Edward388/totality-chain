/-
  lib/acc/AccDnfLook.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): depth-2 lookup
  formulas for the Nisan–Wigderson reconstruction. The table of h on a bits is written as the OR, over the words bs
  with h bs, of the AND of the literals "x_v = b"; it computes h (valsN x vs), has size ≤ 2^a·(1 + a) + 1, depth ≤ 2
  and no MOD gate. Substitution adds depths and keeps the modulus bound, so the reconstructed formula stays in a
  fixed constant-depth ACC class (depth ≤ depth(D) + 2, moduli of D).
    litA, termL, eqW, rowsL, dnfA          the formula
    ev_term, eqW_eq, eqW_refl, any_rows, dnf_ev
    sz_dnf, dp_dnf, mod_dnf                size, depth, moduli
    dp_sub, mod_sub                        substitution: depth adds, moduli kept
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGapBridge

namespace LibAccDnfLook
open Found.Pnp815 LibAccAFSubst LibAccAFTable LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccModelTr LibAccEwAF4

def litA (v : Nat) (b : Bool) : AF := match b with
  | true => .var v
  | false => .neg (.var v)

def termL : List Nat → List Bool → AFL
  | [], _ => .nil
  | _ :: _, [] => .nil
  | v :: vs, b :: bs => .cons (litA v b) (termL vs bs)

def eqW : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: w, b :: bs => (!xor a b) && eqW w bs

def rowsL (h : List Bool → Bool) (vs : List Nat) : List (List Bool) → AFL
  | [] => .nil
  | bs :: L => match h bs with
    | true => .cons (.andG (termL vs bs)) (rowsL h vs L)
    | false => rowsL h vs L

def dnfA (a : Nat) (h : List Bool → Bool) (vs : List Nat) : AF := .orG (rowsL h vs (cube a))

theorem ev_lit (x : Nat → Bool) (v : Nat) (b : Bool) : evA x (litA v b) = !xor (x v) b := by
  cases b with
  | false => show (!(x v)) = !xor (x v) false; cases x v <;> rfl
  | true => show x v = !xor (x v) true; cases x v <;> rfl

theorem ev_term (x : Nat → Bool) : ∀ (vs : List Nat) (bs : List Bool), vs.length = bs.length →
    allA x (termL vs bs) = eqW (valsN x vs) bs
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | v :: vs, b :: bs, h => by
    show (evA x (litA v b) && allA x (termL vs bs)) = ((!xor (x v) b) && eqW (valsN x vs) bs)
    rw [ev_lit, ev_term x vs bs (Nat.succ.inj h)]

theorem eqW_eq : ∀ (w bs : List Bool), eqW w bs = true → w = bs
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: w, b :: bs, h => by
    have h' : ((!xor a b) && eqW w bs) = true := h
    have h1 : (!xor a b) = true := by cases hx : (!xor a b) with
      | true => rfl
      | false => rw [hx] at h'; exact Bool.noConfusion h'
    have h2 : eqW w bs = true := by rw [h1] at h'; exact h'
    have hab : a = b := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h1
    rw [hab, eqW_eq w bs h2]

theorem eqW_refl : ∀ w : List Bool, eqW w w = true
  | [] => rfl
  | a :: w => by
    show ((!xor a a) && eqW w w) = true
    rw [eqW_refl w]; cases a <;> rfl

theorem any_rows (x : Nat → Bool) (h : List Bool → Bool) (vs : List Nat) : ∀ L : List (List Bool),
    (∀ bs, bs ∈ L → bs.length = vs.length) →
    anyA x (rowsL h vs L) = LibAccEwSplit.anyB (fun bs => h bs && eqW (valsN x vs) bs) L
  | [], _ => rfl
  | bs :: L, hL => by
    have ih := any_rows x h vs L (fun b hb => hL b (List.Mem.tail _ hb))
    show anyA x (match h bs with
      | true => .cons (.andG (termL vs bs)) (rowsL h vs L)
      | false => rowsL h vs L) = ((h bs && eqW (valsN x vs) bs) || LibAccEwSplit.anyB _ L)
    cases hb : h bs with
    | true =>
      show (allA x (termL vs bs) || anyA x (rowsL h vs L)) = ((true && eqW (valsN x vs) bs) || _)
      rw [ev_term x vs bs (hL bs (List.Mem.head _)).symm, ih]; rfl
    | false =>
      show anyA x (rowsL h vs L) = ((false && eqW (valsN x vs) bs) || _)
      rw [ih]; rfl

/-- **The DNF computes the table lookup.** -/
theorem dnf_ev (x : Nat → Bool) (a : Nat) (h : List Bool → Bool) (vs : List Nat) (hv : vs.length = a) :
    evA x (dnfA a h vs) = h (valsN x vs) := by
  show anyA x (rowsL h vs (cube a)) = _
  have hc : ∀ bs, bs ∈ cube a → bs.length = vs.length := fun bs hb =>
    (LibAccConcatPos.mem_len_cube a _ (LibAccEwAvg.all_cube a) bs hb).trans hv.symm
  rw [any_rows x h vs (cube a) hc]
  have hw : valsN x vs ∈ cube a := LibAccScan.mem_cube_of_len a _ ((len_valsN x vs).trans hv)
  cases hh : h (valsN x vs) with
  | true => exact LibAccScan.anyB_true _ _ (valsN x vs) hw (by rw [hh, eqW_refl]; rfl)
  | false =>
    refine LibAccScan.anyB_false _ _ (fun bs _ => ?_)
    cases he : eqW (valsN x vs) bs with
    | false => cases h bs <;> rfl
    | true => rw [← eqW_eq _ _ he, hh]; rfl

theorem szL_term : ∀ (vs : List Nat) (bs : List Bool), szL (termL vs bs) ≤ vs.length
  | [], _ => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | v :: vs, b :: bs => by
    show szA (litA v b) + szL (termL vs bs) ≤ vs.length + 1
    have h1 : szA (litA v b) ≤ 1 := by cases b with
      | true => exact Nat.zero_le 1
      | false => exact Nat.le_refl 1
    exact Nat.le_trans (Nat.add_le_add h1 (szL_term vs bs)) (Nat.le_of_eq (Nat.add_comm _ _))

theorem szL_rows (h : List Bool → Bool) (vs : List Nat) : ∀ L : List (List Bool),
    szL (rowsL h vs L) ≤ L.length * (1 + vs.length)
  | [] => Nat.zero_le _
  | bs :: L => by
    have ih := szL_rows h vs L
    show szL (match h bs with
      | true => .cons (.andG (termL vs bs)) (rowsL h vs L)
      | false => rowsL h vs L) ≤ (L.length + 1) * (1 + vs.length)
    rw [Nat.succ_mul]
    cases h bs with
    | true =>
      show (szL (termL vs bs) + 1) + szL (rowsL h vs L) ≤ L.length * (1 + vs.length) + (1 + vs.length)
      have h2 : szL (termL vs bs) + 1 ≤ 1 + vs.length := Nat.le_trans (Nat.add_le_add_right (szL_term vs bs) 1) (Nat.le_of_eq (Nat.add_comm _ _))
      exact Nat.le_trans (Nat.add_le_add h2 ih) (Nat.le_of_eq (Nat.add_comm _ _))
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **Size of the DNF lookup.** -/
theorem sz_dnf (a : Nat) (h : List Bool → Bool) (vs : List Nat) (hv : vs.length = a) :
    szA (dnfA a h vs) ≤ 2 ^ a * (1 + a) + 1 := by
  show szL (rowsL h vs (cube a)) + 1 ≤ _
  have e := szL_rows h vs (cube a)
  rw [LibAccEwAvg.len_cube, hv] at e
  exact Nat.add_le_add_right e 1

theorem dpL_term : ∀ (vs : List Nat) (bs : List Bool), dpL (termL vs bs) = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, b :: bs => by
    show Nat.max (dpA (litA v b)) (dpL (termL vs bs)) = 0
    rw [dpL_term vs bs]; cases b <;> rfl

theorem dpL_rows (h : List Bool → Bool) (vs : List Nat) : ∀ L : List (List Bool), dpL (rowsL h vs L) ≤ 1
  | [] => Nat.zero_le _
  | bs :: L => by
    show dpL (match h bs with
      | true => .cons (.andG (termL vs bs)) (rowsL h vs L)
      | false => rowsL h vs L) ≤ 1
    cases h bs with
    | true =>
      show Nat.max (dpL (termL vs bs) + 1) (dpL (rowsL h vs L)) ≤ 1
      rw [dpL_term]
      exact max_le _ _ _ (Nat.le_refl 1) (dpL_rows h vs L)
    | false => exact dpL_rows h vs L

theorem dp_dnf (a : Nat) (h : List Bool → Bool) (vs : List Nat) : dpA (dnfA a h vs) ≤ 2 :=
  Nat.succ_le_succ (dpL_rows h vs (cube a))

theorem modL_term (M : Nat) : ∀ (vs : List Nat) (bs : List Bool), ModLeL M (termL vs bs)
  | [], _ => trivial
  | _ :: _, [] => trivial
  | v :: vs, b :: bs => ⟨by cases b <;> exact trivial, modL_term M vs bs⟩

theorem modL_rows (M : Nat) (h : List Bool → Bool) (vs : List Nat) : ∀ L : List (List Bool), ModLeL M (rowsL h vs L)
  | [] => trivial
  | bs :: L => by
    show ModLeL M (match h bs with
      | true => .cons (.andG (termL vs bs)) (rowsL h vs L)
      | false => rowsL h vs L)
    cases h bs with
    | true => exact ⟨modL_term M vs bs, modL_rows M h vs L⟩
    | false => exact modL_rows M h vs L

theorem mod_dnf (M a : Nat) (h : List Bool → Bool) (vs : List Nat) : ModLe M (dnfA a h vs) := modL_rows M h vs (cube a)

mutual
theorem dp_sub (σ : Nat → AF) (B : Nat) (hB : ∀ i, dpA (σ i) ≤ B) : ∀ f : AF, dpA (subA σ f) ≤ dpA f + B
  | .var i => by show dpA (σ i) ≤ 0 + B; rw [Nat.zero_add]; exact hB i
  | .neg f => dp_sub σ B hB f
  | .andG l => by
    show dpL (subL σ l) + 1 ≤ dpL l + 1 + B
    exact Nat.le_trans (Nat.add_le_add_right (dpL_sub σ B hB l) 1) (Nat.le_of_eq (by lib_nat))
  | .orG l => by
    show dpL (subL σ l) + 1 ≤ dpL l + 1 + B
    exact Nat.le_trans (Nat.add_le_add_right (dpL_sub σ B hB l) 1) (Nat.le_of_eq (by lib_nat))
  | .modG _ l => by
    show dpL (subL σ l) + 1 ≤ dpL l + 1 + B
    exact Nat.le_trans (Nat.add_le_add_right (dpL_sub σ B hB l) 1) (Nat.le_of_eq (by lib_nat))
theorem dpL_sub (σ : Nat → AF) (B : Nat) (hB : ∀ i, dpA (σ i) ≤ B) : ∀ l : AFL, dpL (subL σ l) ≤ dpL l + B
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (subA σ f)) (dpL (subL σ l)) ≤ Nat.max (dpA f) (dpL l) + B
    exact max_le _ _ _ (Nat.le_trans (dp_sub σ B hB f) (Nat.add_le_add_right (max_l _ _) B))
      (Nat.le_trans (dpL_sub σ B hB l) (Nat.add_le_add_right (max_r _ _) B))
end

mutual
theorem mod_sub (M : Nat) (σ : Nat → AF) (hM : ∀ i, ModLe M (σ i)) : ∀ f : AF, ModLe M f → ModLe M (subA σ f)
  | .var i, _ => hM i
  | .neg f, h => mod_sub M σ hM f h
  | .andG l, h => modL_sub M σ hM l h
  | .orG l, h => modL_sub M σ hM l h
  | .modG _ l, h => ⟨h.1, modL_sub M σ hM l h.2⟩
theorem modL_sub (M : Nat) (σ : Nat → AF) (hM : ∀ i, ModLe M (σ i)) : ∀ l : AFL, ModLeL M l → ModLeL M (subL σ l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mod_sub M σ hM f h.1, modL_sub M σ hM l h.2⟩
end

end LibAccDnfLook

#print axioms LibAccDnfLook.ev_lit
#print axioms LibAccDnfLook.ev_term
#print axioms LibAccDnfLook.eqW_eq
#print axioms LibAccDnfLook.eqW_refl
#print axioms LibAccDnfLook.any_rows
#print axioms LibAccDnfLook.dnf_ev
#print axioms LibAccDnfLook.szL_term
#print axioms LibAccDnfLook.szL_rows
#print axioms LibAccDnfLook.sz_dnf
#print axioms LibAccDnfLook.dpL_term
#print axioms LibAccDnfLook.dpL_rows
#print axioms LibAccDnfLook.dp_dnf
#print axioms LibAccDnfLook.modL_term
#print axioms LibAccDnfLook.modL_rows
#print axioms LibAccDnfLook.mod_dnf
#print axioms LibAccDnfLook.dp_sub
#print axioms LibAccDnfLook.dpL_sub
#print axioms LibAccDnfLook.mod_sub
#print axioms LibAccDnfLook.modL_sub
