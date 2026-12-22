/-
  lib/acc/AccNofInAccD.lean — T46 shared library, P vs NP cell 5' (REQUESTS 2026-12-20 20:04, window 5): the
  number-on-forehead goal packaged against a code-length ACC0 class of window 5's InAccD shape. Generic over the code
  length enc and the list assignment asg (window 5 instantiates enc f := |encA f []| and asg := Pnp191.asg).
    ct, ev_ct           fix every variable ≥ n to false (OR of nothing): ct n f on y is f on cut n y
    mods_ct, dp_ct, sz_ct, fan_ct   moduli kept, depth + 1, size + leaves, fan-in kept
    pre, asg_pre        the first n bits as a list; asg (pre y n) agrees with cut n y
    nof_no_formula      NofGoal part (Fn L n) (Km n (M+2) (d+1)) (Sm n (M+2) (d+1)) (c·p) ⇒ no formula with
                        enc ≤ p, depth ≤ d, moduli ≤ M decides L on length n, when szA + lvA + fanA ≤ c·enc
    nof_not_inacc       hence, if for every e, d, M some length n carries the goal at size c·pe e n, L is outside the
                        class ∃ e d M, ∀ n, ∃ f, enc f ≤ pe e n ∧ dpA f ≤ d ∧ ModLe M f ∧ f decides L on length n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConvModel
import lib.acc.AccRestrict

namespace LibAccNofInAccD
open Found.Pnp815 LibAccToLC LibAccToLCShape LibAccModelTr LibAccRestrict LibAccConvModel LibAccNofGoal LibAccSymModel

mutual
def ct (n : Nat) : AF → AF
  | .var i => match Nat.blt i n with
    | true => .var i
    | false => .orG .nil
  | .neg f => .neg (ct n f)
  | .andG l => .andG (ctL n l)
  | .orG l => .orG (ctL n l)
  | .modG m l => .modG m (ctL n l)
def ctL (n : Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (ct n f) (ctL n l)
end

section
variable (n : Nat) (y : Nat → Bool)

mutual
theorem ev_ct : ∀ f : AF, evA y (ct n f) = evA (cut n y) f
  | .var i => by
    show evA y (match Nat.blt i n with | true => .var i | false => .orG .nil) = (Nat.blt i n && y i)
    cases Nat.blt i n <;> rfl
  | .neg f => by
    show (!(evA y (ct n f))) = !(evA (cut n y) f)
    rw [ev_ct f]
  | .andG l => all_ct l
  | .orG l => any_ct l
  | .modG m l => by
    show (match cntM y m (ctL n l) with | 0 => false | _ + 1 => true) =
      (match cntM (cut n y) m l with | 0 => false | _ + 1 => true)
    rw [cnt_ct m l]
theorem all_ct : ∀ l : AFL, allA y (ctL n l) = allA (cut n y) l
  | .nil => rfl
  | .cons f l => by
    show (evA y (ct n f) && allA y (ctL n l)) = (evA (cut n y) f && allA (cut n y) l)
    rw [ev_ct f, all_ct l]
theorem any_ct : ∀ l : AFL, anyA y (ctL n l) = anyA (cut n y) l
  | .nil => rfl
  | .cons f l => by
    show (evA y (ct n f) || anyA y (ctL n l)) = (evA (cut n y) f || anyA (cut n y) l)
    rw [ev_ct f, any_ct l]
theorem cnt_ct (m : Nat) : ∀ l : AFL, cntM y m (ctL n l) = cntM (cut n y) m l
  | .nil => rfl
  | .cons f l => by
    show (match evA y (ct n f) with | true => wrapM m (cntM y m (ctL n l) + 1) | false => cntM y m (ctL n l)) =
      (match evA (cut n y) f with | true => wrapM m (cntM (cut n y) m l + 1) | false => cntM (cut n y) m l)
    rw [ev_ct f, cnt_ct m l]
end

end

mutual
theorem mods_ct (n M : Nat) : ∀ f : AF, ModLe M f → ModLe M (ct n f)
  | .var i, _ => by
    show ModLe M (match Nat.blt i n with | true => .var i | false => .orG .nil)
    cases Nat.blt i n with
    | true => trivial
    | false => trivial
  | .neg f, h => mods_ct n M f h
  | .andG l, h => modsL_ct n M l h
  | .orG l, h => modsL_ct n M l h
  | .modG _ l, h => ⟨h.1, modsL_ct n M l h.2⟩
theorem modsL_ct (n M : Nat) : ∀ l : AFL, ModLeL M l → ModLeL M (ctL n l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mods_ct n M f h.1, modsL_ct n M l h.2⟩
end

mutual
theorem mods_up (M : Nat) : ∀ f : AF, ModLe M f → ModLe (M + 2) f
  | .var _, _ => trivial
  | .neg f, h => mods_up M f h
  | .andG l, h => modsL_up M l h
  | .orG l, h => modsL_up M l h
  | .modG _ l, h => ⟨Nat.le_trans h.1 (Nat.le_add_right M 2), modsL_up M l h.2⟩
theorem modsL_up (M : Nat) : ∀ l : AFL, ModLeL M l → ModLeL (M + 2) l
  | .nil, _ => trivial
  | .cons f l, h => ⟨mods_up M f h.1, modsL_up M l h.2⟩
end

mutual
theorem sz_ct (n : Nat) : ∀ f : AF, szA (ct n f) ≤ szA f + lvA f
  | .var i => by
    show szA (match Nat.blt i n with | true => .var i | false => .orG .nil) ≤ 0 + 1
    cases Nat.blt i n with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _
  | .neg f => by
    show szA (ct n f) + 1 ≤ szA f + 1 + lvA f
    exact Nat.le_trans (Nat.succ_le_succ (sz_ct n f)) (Nat.le_of_eq (by lib_nat))
  | .andG l => by
    show szL (ctL n l) + 1 ≤ szL l + 1 + lvL l
    exact Nat.le_trans (Nat.succ_le_succ (szL_ct n l)) (Nat.le_of_eq (by lib_nat))
  | .orG l => by
    show szL (ctL n l) + 1 ≤ szL l + 1 + lvL l
    exact Nat.le_trans (Nat.succ_le_succ (szL_ct n l)) (Nat.le_of_eq (by lib_nat))
  | .modG _ l => by
    show szL (ctL n l) + 1 ≤ szL l + 1 + lvL l
    exact Nat.le_trans (Nat.succ_le_succ (szL_ct n l)) (Nat.le_of_eq (by lib_nat))
theorem szL_ct (n : Nat) : ∀ l : AFL, szL (ctL n l) ≤ szL l + lvL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show szA (ct n f) + szL (ctL n l) ≤ szA f + szL l + (lvA f + lvL l)
    exact Nat.le_trans (Nat.add_le_add (sz_ct n f) (szL_ct n l)) (Nat.le_of_eq (by lib_nat))
end

mutual
theorem dp_ct (n : Nat) : ∀ f : AF, dpA (ct n f) ≤ dpA f + 1
  | .var i => by
    show dpA (match Nat.blt i n with | true => .var i | false => .orG .nil) ≤ 0 + 1
    cases Nat.blt i n with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _
  | .neg f => dp_ct n f
  | .andG l => Nat.succ_le_succ (dpL_ct n l)
  | .orG l => Nat.succ_le_succ (dpL_ct n l)
  | .modG _ l => Nat.succ_le_succ (dpL_ct n l)
theorem dpL_ct (n : Nat) : ∀ l : AFL, dpL (ctL n l) ≤ dpL l + 1
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (ct n f)) (dpL (ctL n l)) ≤ Nat.max (dpA f) (dpL l) + 1
    exact max_le' (Nat.le_trans (dp_ct n f) (Nat.succ_le_succ (max_le_l _ _)))
      (Nat.le_trans (dpL_ct n l) (Nat.succ_le_succ (max_le_r _ _)))
end

theorem len_ctL (n : Nat) : ∀ l : AFL, lenL (ctL n l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_ctL n l)

mutual
theorem fan_ct (n : Nat) : ∀ f : AF, fanA (ct n f) ≤ fanA f
  | .var i => by
    show fanA (match Nat.blt i n with | true => .var i | false => .orG .nil) ≤ 0
    cases Nat.blt i n with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_refl _
  | .neg f => fan_ct n f
  | .andG l => by
    show Nat.max (lenL (ctL n l)) (fanL (ctL n l)) ≤ Nat.max (lenL l) (fanL l)
    rw [len_ctL]; exact max_le' (max_le_l _ _) (Nat.le_trans (fanL_ct n l) (max_le_r _ _))
  | .orG l => by
    show Nat.max (lenL (ctL n l)) (fanL (ctL n l)) ≤ Nat.max (lenL l) (fanL l)
    rw [len_ctL]; exact max_le' (max_le_l _ _) (Nat.le_trans (fanL_ct n l) (max_le_r _ _))
  | .modG _ l => by
    show Nat.max (lenL (ctL n l)) (fanL (ctL n l)) ≤ Nat.max (lenL l) (fanL l)
    rw [len_ctL]; exact max_le' (max_le_l _ _) (Nat.le_trans (fanL_ct n l) (max_le_r _ _))
theorem fanL_ct (n : Nat) : ∀ l : AFL, fanL (ctL n l) ≤ fanL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show Nat.max (fanA (ct n f)) (fanL (ctL n l)) ≤ Nat.max (fanA f) (fanL l)
    exact max_le' (Nat.le_trans (fan_ct n f) (max_le_l _ _)) (Nat.le_trans (fanL_ct n l) (max_le_r _ _))
end

/-- the first n bits of y as a list. -/
def pre (y : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => y 0 :: pre (fun t => y (t + 1)) n

theorem len_pre : ∀ n (y : Nat → Bool), (pre y n).length = n
  | 0, _ => rfl
  | n + 1, y => congrArg (· + 1) (len_pre n (fun t => y (t + 1)))

theorem pre_congr : ∀ n (y y' : Nat → Bool), (∀ t, t < n → y t = y' t) → pre y n = pre y' n
  | 0, _, _, _ => rfl
  | n + 1, y, y', h => by
    show y 0 :: pre (fun t => y (t + 1)) n = y' 0 :: pre (fun t => y' (t + 1)) n
    rw [h 0 (Nat.succ_pos n), pre_congr n (fun t => y (t + 1)) (fun t => y' (t + 1))
      (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))]

theorem blt_lt : ∀ t n : Nat, t < n → Nat.blt t n = true
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | t + 1, n + 1, h => (blt_lt t n (Nat.lt_of_succ_lt_succ h) : Nat.blt t n = true)

theorem cut_lt (n : Nat) (y : Nat → Bool) (t : Nat) (h : t < n) : cut n y t = y t := by
  show (Nat.blt t n && y t) = y t
  rw [blt_lt t n h]; rfl

theorem blt_succ (t n : Nat) : Nat.blt (t + 1) (n + 1) = Nat.blt t n := rfl

/-- the language read on the first n bits. -/
def Fn (L : List Bool → Bool) (n : Nat) (y : Nat → Bool) : Bool := L (pre y n)

theorem fn_cut (L : List Bool → Bool) (n : Nat) (y : Nat → Bool) : Fn L n y = Fn L n (cut n y) :=
  congrArg L (pre_congr n y (cut n y) (fun t ht => (cut_lt n y t ht).symm))

section
variable (asg : List Bool → Nat → Bool) (h0 : ∀ i, asg [] i = false) (h1 : ∀ b x, asg (b :: x) 0 = b)
  (h2 : ∀ b x i, asg (b :: x) (i + 1) = asg x i)
include h0 h1 h2

theorem asg_pre : ∀ n (y : Nat → Bool) (i : Nat), asg (pre y n) i = cut n y i
  | 0, y, i => h0 i
  | n + 1, y, 0 => h1 _ _
  | n + 1, y, i + 1 => by
    show asg (y 0 :: pre (fun t => y (t + 1)) n) (i + 1) = (Nat.blt (i + 1) (n + 1) && y (i + 1))
    rw [h2, asg_pre n (fun t => y (t + 1)) i, blt_succ]
    rfl

/-- **No small formula, from the NOF goal.** -/
theorem nof_no_formula (enc : AF → Nat) (c : Nat) (henc : ∀ f, szA f + lvA f + fanA f ≤ c * enc f)
    (L : List Bool → Bool) (p d M n : Nat) (part : Nat → Nat)
    (hg : NofGoal part (Fn L n) (Km n (M + 2) (d + 1)) (Sm n (M + 2) (d + 1)) (c * p)) :
    ¬ ∃ f : AF, enc f ≤ p ∧ dpA f ≤ d ∧ ModLe M f ∧ ∀ x : List Bool, x.length = n → evA (asg x) f = L x :=
  fun ⟨f, he, hd, hm, hf⟩ => by
    have hM : 2 ≤ M + 2 := Nat.le_add_left 2 M
    let g : AccM (M + 2) (d + 1) := ⟨ct n f, mods_ct n (M + 2) f (mods_up M f hm), Nat.le_trans (dp_ct n f) (Nat.succ_le_succ hd)⟩
    have hs : sizeM g ≤ c * p := by
      show szA (ct n f) + fanA (ct n f) ≤ c * p
      exact Nat.le_trans (Nat.add_le_add (sz_ct n f) (fan_ct n f))
        (Nat.le_trans (henc f) (Nat.mul_le_mul_left c he))
    have hv : ∀ y, evM g y = Fn L n y := fun y => by
      show evA y (ct n f) = L (pre y n)
      rw [ev_ct, ← hf (pre y n) (len_pre n y)]
      exact ev_congr _ _ (fun i => (asg_pre asg h0 h1 h2 n y i).symm) f
    exact nof_model n (M + 2) (d + 1) hM (Fn L n) (fn_cut L n) (c * p) part hg g hs hv

/-- **The NOF goal at every parameter puts L outside the code-length class.** -/
theorem nof_not_inacc (enc : AF → Nat) (c : Nat) (henc : ∀ f, szA f + lvA f + fanA f ≤ c * enc f)
    (L : List Bool → Bool) (P : Type) (pe : P → Nat → Nat)
    (hall : ∀ (e : P) (d M : Nat), ∃ n part,
      NofGoal part (Fn L n) (Km n (M + 2) (d + 1)) (Sm n (M + 2) (d + 1)) (c * pe e n)) :
    ¬ ∃ (e : P) (d M : Nat), ∀ n, ∃ f : AF, enc f ≤ pe e n ∧ dpA f ≤ d ∧ ModLe M f ∧
      ∀ x : List Bool, x.length = n → evA (asg x) f = L x :=
  fun ⟨e, d, M, h⟩ => match hall e d M with
    | ⟨n, part, hg⟩ => nof_no_formula asg h0 h1 h2 enc c henc L (pe e n) d M n part hg (h n)

end

end LibAccNofInAccD

#print axioms LibAccNofInAccD.ev_ct
#print axioms LibAccNofInAccD.all_ct
#print axioms LibAccNofInAccD.any_ct
#print axioms LibAccNofInAccD.cnt_ct
#print axioms LibAccNofInAccD.mods_ct
#print axioms LibAccNofInAccD.modsL_ct
#print axioms LibAccNofInAccD.mods_up
#print axioms LibAccNofInAccD.modsL_up
#print axioms LibAccNofInAccD.sz_ct
#print axioms LibAccNofInAccD.szL_ct
#print axioms LibAccNofInAccD.dp_ct
#print axioms LibAccNofInAccD.dpL_ct
#print axioms LibAccNofInAccD.len_ctL
#print axioms LibAccNofInAccD.fan_ct
#print axioms LibAccNofInAccD.fanL_ct
#print axioms LibAccNofInAccD.len_pre
#print axioms LibAccNofInAccD.pre_congr
#print axioms LibAccNofInAccD.blt_lt
#print axioms LibAccNofInAccD.cut_lt
#print axioms LibAccNofInAccD.blt_succ
#print axioms LibAccNofInAccD.fn_cut
#print axioms LibAccNofInAccD.asg_pre
#print axioms LibAccNofInAccD.nof_no_formula
#print axioms LibAccNofInAccD.nof_not_inacc
