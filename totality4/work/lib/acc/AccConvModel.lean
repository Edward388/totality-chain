/-
  lib/acc/AccConvModel.lean — T46 shared library, P vs NP cell 5' (round 34): the conversion Conv of AccNofGoal as a
  theorem, from the existing quasi-polynomial Beigel–Tarui conversion of cell 3 (AccSymModel.acc_sym_model). For the
  formulas of window 5's ACC0 model with moduli ≤ M and depth ≤ d (the subtype AccM M d), measured by szA + fanA, and
  any target F that reads only the first n bits,
      Conv (AccM M d) evM sizeM F (Km n M d) (Sm n M d) s     for every s,
  with Km s = (cC M M g · depth (Bm s))^(kKm g), Sm s = 2^(Km s), g = (M·M + 1)(d + 1),
  Bm s = M·M + n + 1 + (M·M + 1)(s + 1).
    cut, cnt_cut            inputs cut to the first n bits; the AND count on the cut input is the count of the
                            filtered terms
    conv_model              the Conv statement
    nof_model               the number-on-forehead route with Conv discharged: NofGoal ⇒ no small formula computes F
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymModel
import lib.acc.AccConvSize

namespace LibAccConvModel
open Found.Pnp815 LibAccToLCShape LibAccClosedBound LibAccMixedClosedB LibAccModelTr LibAccSymModel LibAccConvBT LibAccNofGoal LibAccPolAnd LibAccShortSize LibAccConvSize

def cut (n : Nat) (x : Nat → Bool) (i : Nat) : Bool := Nat.blt i n && x i

theorem cut_ge (n : Nat) (x : Nat → Bool) (i : Nat) (h : n ≤ i) : cut n x i = false := by
  unfold cut; rw [blt_false h]; rfl

theorem allT_cut (n : Nat) (x : Nat → Bool) : ∀ T : List Nat,
    allT (cut n x) T = (allLt n T && LibAccMagNof.evT x T)
  | [] => rfl
  | i :: T => by
    show (cut n x i && allT (cut n x) T) = ((Nat.blt i n && allLt n T) && (x i && LibAccMagNof.evT x T))
    rw [allT_cut n x T]; unfold cut
    cases Nat.blt i n <;> cases allLt n T <;> cases x i <;> rfl

theorem cnt_cut (n : Nat) (x : Nat → Bool) : ∀ L : List (List Nat),
    cntA (cut n x) L = LibAccMagNof.cntT x (filtT n L)
  | [] => rfl
  | T :: L => by
    show (match allT (cut n x) T with | true => 1 | false => 0) + cntA (cut n x) L =
      LibAccMagNof.cntT x (cond (allLt n T) (T :: filtT n L) (filtT n L))
    rw [allT_cut, cnt_cut n x L]
    cases allLt n T with
    | false => exact Nat.zero_add _
    | true =>
      show (match LibAccMagNof.evT x T with | true => 1 | false => 0) + LibAccMagNof.cntT x (filtT n L) =
        LibAccMagNof.cntT x (filtT n L) + cond (LibAccMagNof.evT x T) 1 0
      cases LibAccMagNof.evT x T with
      | false => exact Nat.zero_add _
      | true => exact Nat.add_comm _ _

theorem allLen_fanL {K : Nat} : ∀ L : List (List Nat), FanL K L → LibAccMagNof.AllLen K L
  | [], _ => trivial
  | _ :: L, h => ⟨h.1, allLen_fanL L h.2⟩

theorem lenL_eq' : ∀ L : List (List Nat), lenL L = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (lenL_eq' L)

/-- window 5's ACC0 formulas with moduli ≤ M and depth ≤ d. -/
def AccM (M d : Nat) : Type := {f : AF // ModLe M f ∧ dpA f ≤ d}

def evM {M d : Nat} (c : AccM M d) (x : Nat → Bool) : Bool := evA x c.1

def sizeM {M d : Nat} (c : AccM M d) : Nat := szA c.1 + fanA c.1

def Bm (n M s : Nat) : Nat := M * M + n + 1 + (M * M + 1) * (s + 1)

def Km (n M d : Nat) (s : Nat) : Nat :=
  (cC M M ((M * M + 1) * (d + 1)) * LibAccAmpDepth.depth (Bm n M s)) ^ kKm ((M * M + 1) * (d + 1))

def Sm (n M d : Nat) (s : Nat) : Nat := 2 ^ Km n M d s

/-- **Conv holds**: every small formula of the model is one SYM gate over AND terms of quasi-polynomial size. -/
theorem conv_model (n M d : Nat) (hM : 2 ≤ M) (F : (Nat → Bool) → Bool) (hF : ∀ x, F x = F (cut n x)) (s : Nat) :
    Conv (AccM M d) evM sizeM F (Km n M d) (Sm n M d) s := by
  intro c hs he
  have hBs : s + 1 ≤ Bm n M s := by
    unfold Bm
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _))) (Nat.le_add_left _ _)
  have hfan : fanA c.1 ≤ Bm n M s :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hs) (Nat.le_trans (Nat.le_succ s) hBs)
  have hn : n + 1 ≤ Bm n M s := by
    unfold Bm
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left n (M * M))) (Nat.le_add_right _ _)
  have hMB : M * M ≤ Bm n M s := by
    unfold Bm
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right (M * M) (n + 1)) (Nat.le_of_eq (by generalize M * M = a; lib_nat)))
      (Nat.le_add_right _ _)
  have hsz : (M * M + 1) * (szA c.1 + 1) ≤ 2 * Bm n M s := by
    have h1 : szA c.1 ≤ s := Nat.le_trans (Nat.le_add_right _ _) hs
    have h2 : (M * M + 1) * (szA c.1 + 1) ≤ Bm n M s := by
      unfold Bm
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ h1)) (Nat.le_add_left _ _)
    exact Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ 1)))
  match acc_sym_model n M d (Bm n M s) c.1 hM c.2.1 c.2.2 hfan hn hMB hsz with
  | ⟨L, F', hv, hfl, hl⟩ =>
    refine ⟨F', filtT n L, allLen_filt n _ L (allLen_fanL L hfl), ?_, fun x => ?_⟩
    · rw [lenL_eq'] at hl
      exact Nat.le_trans (len_filt n L) (Nat.le_of_lt hl)
    · rw [hF x, ← he (cut n x)]
      show evA (cut n x) c.1 = _
      rw [hv (cut n x) (fun i hi => cut_ge n x i hi), cnt_cut]

/-- **NOF route with Conv discharged**: the only remaining input is NofGoal (wall W6). -/
theorem nof_model (n M d : Nat) (hM : 2 ≤ M) (F : (Nat → Bool) → Bool) (hF : ∀ x, F x = F (cut n x)) (s : Nat)
    (part : Nat → Nat) (hg : NofGoal part F (Km n M d) (Sm n M d) s) :
    ∀ c : AccM M d, sizeM c ≤ s → ¬ ∀ x, evM c x = F x :=
  nof_to_acc (AccM M d) evM sizeM F (Km n M d) (Sm n M d) s part (conv_model n M d hM F hF s) hg

end LibAccConvModel

#print axioms LibAccConvModel.cut_ge
#print axioms LibAccConvModel.allT_cut
#print axioms LibAccConvModel.cnt_cut
#print axioms LibAccConvModel.allLen_fanL
#print axioms LibAccConvModel.lenL_eq'
#print axioms LibAccConvModel.conv_model
#print axioms LibAccConvModel.nof_model
