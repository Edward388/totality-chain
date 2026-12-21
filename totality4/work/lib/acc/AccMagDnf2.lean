/-
  lib/acc/AccMagDnf2.lean — T46 shared library, P vs NP cell 5' route B2-1 (work/PNP_MAG.md): the size of the
  translation tr of AccMagDnf for nested oracle gates. lvO counts variable leaves, odO the nesting depth of oracle
  gates. With W = 5·2^l:
    sz_tr        fiO g ≤ l  ⇒  szA (tr O g) ≤ W^(odO g) · (szO g + lvO g)
    loc_nested   a lower bound LB L (W^d · S) for ordinary formulas gives LBloc' L S d l: no oracle formula with
                 size + leaves ≤ S, oracle depth ≤ d and fan-in ≤ l computes L, for any oracle
  so a lower-bound technique localizes with a factor (5·2^l)^d: quasi-polynomial when l and d are polylog.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagDnf

namespace LibAccMagDnf2
open Found.Pnp815 LibAccMagLocal LibAccMagDnf

mutual
def lvO : OF → Nat
  | .var _ => 1
  | .neg f => lvO f
  | .andG l => lvOL l
  | .orG l => lvOL l
  | .modG _ l => lvOL l
  | .orc l => lvOL l
def lvOL : OFL → Nat
  | .nil => 0
  | .cons f l => lvO f + lvOL l
end

mutual
def odO : OF → Nat
  | .var _ => 0
  | .neg f => odO f
  | .andG l => odOL l
  | .orG l => odOL l
  | .modG _ l => odOL l
  | .orc l => odOL l + 1
def odOL : OFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (odO f) (odOL l)
end

theorem pow_pos1 {W : Nat} (hW : 1 ≤ W) : ∀ d : Nat, 1 ≤ W ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.le_trans (pow_pos1 hW d) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hW))

theorem pw_mono {W : Nat} (hW : 1 ≤ W) {a b : Nat} (h : a ≤ b) : W ^ a ≤ W ^ b := by
  match Nat.le.dest h with
  | ⟨k, hk⟩ =>
    rw [← hk]
    clear hk h
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hW))

theorem szL_tr (O : List Bool → Bool) : ∀ l : OFL, szL (trL O l) = sumSz (trLs O l)
  | .nil => rfl
  | .cons f l => congrArg (szA (tr O f) + ·) (szL_tr O l)

theorem len_trLs (O : List Bool → Bool) : ∀ l : OFL, (trLs O l).length = lenOL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_trLs O l)

theorem le_max_l' (a b : Nat) : a ≤ Nat.max a b := LibAccToLC.max_le_l a b
theorem le_max_r' (a b : Nat) : b ≤ Nat.max a b := LibAccToLC.max_le_r a b

theorem ar1 (Q X Y : Nat) (hQ : 1 ≤ Q) (h : X ≤ Q * Y) : X + 1 ≤ Q * (Y + 1) :=
  Nat.le_trans (Nat.add_le_add h hQ) (Nat.le_of_eq (by lib_nat))

theorem cons_ar (Wa Wb Wm X Y x y : Nat) (ha : Wa ≤ Wm) (hb : Wb ≤ Wm) (hx : x ≤ Wa * X) (hy : y ≤ Wb * Y) :
    x + y ≤ Wm * (X + Y) :=
  Nat.le_trans (Nat.add_le_add (Nat.le_trans hx (Nat.mul_le_mul_right X ha)) (Nat.le_trans hy (Nat.mul_le_mul_right Y hb)))
    (Nat.le_of_eq (by lib_nat))

theorem orc_ar (a k l Q S T : Nat) (hk : 2 ^ k ≤ 2 ^ l) (hQ : 1 ≤ Q) (hs : T ≤ Q * S) (hsh : a + 4 ≤ 2 ^ k * (2 * T + 5)) :
    a ≤ Q * (5 * 2 ^ l) * (S + 1) := by
  refine Nat.le_trans (Nat.le_add_right a 4) (Nat.le_trans hsh ?_)
  refine Nat.le_trans (Nat.mul_le_mul_right _ hk) ?_
  generalize 2 ^ l = P
  have h5 : 5 ≤ 5 * Q := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 5).symm) (Nat.mul_le_mul_left 5 hQ)
  refine Nat.le_trans (Nat.mul_le_mul_left P (Nat.add_le_add (Nat.mul_le_mul_left 2 hs) h5)) ?_
  have h25 : 2 * (Q * S) ≤ 5 * (Q * S) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 5)
  refine Nat.le_trans (Nat.mul_le_mul_left P (Nat.add_le_add_right h25 _)) (Nat.le_of_eq ?_)
  lib_nat

theorem one_le_W (l : Nat) : 1 ≤ 5 * 2 ^ l :=
  Nat.le_trans (one_le_pow2 l) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (by decide : 1 ≤ 5)))

theorem lstA (Q X a c : Nat) (hQ : 1 ≤ Q) (h : X ≤ Q * (a + c)) : X + 1 ≤ Q * (a + 1 + c) :=
  Nat.le_trans (ar1 Q X (a + c) hQ h) (Nat.le_of_eq (by generalize Q = Q'; lib_nat))

mutual
theorem sz_tr (O : List Bool → Bool) (l : Nat) : ∀ g : OF, fiO g ≤ l →
    szA (tr O g) ≤ (5 * 2 ^ l) ^ (odO g) * (szO g + lvO g)
  | .var _, _ => Nat.zero_le _
  | .neg f, h => by
    have ih := sz_tr O l f h
    refine Nat.le_trans (ar1 _ _ _ (pow_pos1 (one_le_W l) _) ih) (Nat.le_of_eq ?_)
    show (5 * 2 ^ l) ^ odO f * (szO f + lvO f + 1) = (5 * 2 ^ l) ^ odO f * (szO f + 1 + lvO f)
    generalize (5 * 2 ^ l) ^ odO f = Q; generalize szO f = a; generalize lvO f = b; lib_nat
  | .andG ls, h => by
    show szL (trL O ls) + 1 ≤ (5 * 2 ^ l) ^ (odOL ls) * (szOL ls + 1 + lvOL ls)
    rw [szL_tr]
    exact lstA _ _ _ _ (pow_pos1 (one_le_W l) _) (szL_trb O l ls h)
  | .orG ls, h => by
    show szL (trL O ls) + 1 ≤ (5 * 2 ^ l) ^ (odOL ls) * (szOL ls + 1 + lvOL ls)
    rw [szL_tr]
    exact lstA _ _ _ _ (pow_pos1 (one_le_W l) _) (szL_trb O l ls h)
  | .modG _ ls, h => by
    show szL (trL O ls) + 1 ≤ (5 * 2 ^ l) ^ (odOL ls) * (szOL ls + 1 + lvOL ls)
    rw [szL_tr]
    exact lstA _ _ _ _ (pow_pos1 (one_le_W l) _) (szL_trb O l ls h)
  | .orc ls, h => by
    have hl : lenOL ls ≤ l := Nat.le_trans (le_max_l' _ _) h
    have hf : fiOL ls ≤ l := Nat.le_trans (le_max_r' _ _) h
    have ih := szL_trb O l ls hf
    have hsh := sz_sh (trLs O ls) O
    rw [len_trLs] at hsh
    have := orc_ar _ _ l _ _ _ (pw_mono (by decide : 1 ≤ 2) hl) (pow_pos1 (one_le_W l) _) ih hsh
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    show (5 * 2 ^ l) ^ odOL ls * (5 * 2 ^ l) * (szOL ls + lvOL ls + 1) =
      (5 * 2 ^ l) ^ odOL ls * (5 * 2 ^ l) * (szOL ls + 1 + lvOL ls)
    generalize (5 * 2 ^ l) ^ odOL ls * (5 * 2 ^ l) = Q; generalize szOL ls = a; generalize lvOL ls = b; lib_nat
theorem szL_trb (O : List Bool → Bool) (l : Nat) : ∀ ls : OFL, fiOL ls ≤ l →
    sumSz (trLs O ls) ≤ (5 * 2 ^ l) ^ (odOL ls) * (szOL ls + lvOL ls)
  | .nil, _ => Nat.zero_le _
  | .cons f ls, h => by
    have h1 := sz_tr O l f (Nat.le_trans (le_max_l' _ _) h)
    have h2 := szL_trb O l ls (Nat.le_trans (le_max_r' _ _) h)
    refine Nat.le_trans (cons_ar _ _ _ _ _ _ _ (pw_mono (one_le_W l) (le_max_l' (odO f) (odOL ls)))
      (pw_mono (one_le_W l) (le_max_r' (odO f) (odOL ls))) h1 h2) (Nat.le_of_eq ?_)
    show (5 * 2 ^ l) ^ Nat.max (odO f) (odOL ls) * (szO f + lvO f + (szOL ls + lvOL ls)) =
      (5 * 2 ^ l) ^ Nat.max (odO f) (odOL ls) * (szO f + szOL ls + (lvO f + lvOL ls))
    generalize (5 * 2 ^ l) ^ Nat.max (odO f) (odOL ls) = Q
    generalize szO f = a; generalize lvO f = b; generalize szOL ls = c; generalize lvOL ls = e; lib_nat
end

/-- no oracle formula with size + leaves ≤ S, oracle depth ≤ d and fan-in ≤ l computes L, for any oracle. -/
def LBloc' (L : (Nat → Bool) → Bool) (S d l : Nat) : Prop :=
  ∀ O : List Bool → Bool, ∀ g : OF, szO g + lvO g ≤ S → odO g ≤ d → fiO g ≤ l → ∃ x, evO O x g ≠ L x

/-- **A lower bound localizes with a factor (5·2^l)^d.** -/
theorem loc_nested (L : (Nat → Bool) → Bool) (S d l : Nat) (h : LB L ((5 * 2 ^ l) ^ d * S)) : LBloc' L S d l :=
  fun O g hS hd hl => match h (tr O g) (Nat.le_trans (sz_tr O l g hl)
      (Nat.mul_le_mul (pw_mono (one_le_W l) hd) hS)) with
  | ⟨x, hx⟩ => ⟨x, fun e => hx ((ev_tr O x g).trans e)⟩

end LibAccMagDnf2

#print axioms LibAccMagDnf2.pow_pos1
#print axioms LibAccMagDnf2.pw_mono
#print axioms LibAccMagDnf2.szL_tr
#print axioms LibAccMagDnf2.len_trLs
#print axioms LibAccMagDnf2.le_max_l'
#print axioms LibAccMagDnf2.le_max_r'
#print axioms LibAccMagDnf2.ar1
#print axioms LibAccMagDnf2.cons_ar
#print axioms LibAccMagDnf2.orc_ar
#print axioms LibAccMagDnf2.one_le_W
#print axioms LibAccMagDnf2.lstA
#print axioms LibAccMagDnf2.sz_tr
#print axioms LibAccMagDnf2.szL_trb
#print axioms LibAccMagDnf2.loc_nested
