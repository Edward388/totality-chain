/-
  lib/acc/AccGdecPoly.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (end of P3 (B)): a
  function that is a polynomial of degree ≤ D on every line of points of length m is, on those points, one
  polynomial of degree ≤ D in each variable. The function is extended by zero off length m (gT), which is low on
  every axis line (axlow_of_line, via aff_app and aff_axis), and axis_poly applies (line_low_poly). With line_dec this
  gives the decoded function gdec as a polynomial (gdec_poly).
    len_app, app_assoc, add_cancel, aff_app, LineLow, gT, gT_eq, gT_ne, axlow_of_line, line_low_poly, gdec_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLineDecode

namespace LibAccGdecPoly
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridVote LibAccRowFail LibAccStrongMaj LibAccVoteCount LibAccLineDecode LibAccAxisPoly LibAccIdTest LibAccMPLin LibAccMultiLine

section
variable {X : Type}

theorem len_app : ∀ l1 l2 : List X, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_app l1 l2, Nat.add_right_comm]

theorem app_assoc : ∀ l1 l2 l3 : List X, (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _ => rfl
  | x :: l1, l2, l3 => congrArg (x :: ·) (app_assoc l1 l2 l3)

end

theorem add_cancel : ∀ (p a b : Nat), p + a = p + b → a = b
  | 0, a, b, h => (Nat.zero_add a).symm.trans (h.trans (Nat.zero_add b))
  | p + 1, a, b, h => by
    have h' : (p + a) + 1 = (p + b) + 1 := (Nat.add_right_comm p 1 a).symm.trans (h.trans (Nat.add_right_comm p 1 b))
    exact add_cancel p a b (Nat.succ.inj h')

variable {R : Type} (F : FFData R)

theorem aff_app (c : R) : ∀ (b1 h1 b2 h2 : List R), b1.length = h1.length →
    aff F (b1 ++ b2) c (h1 ++ h2) = aff F b1 c h1 ++ aff F b2 c h2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => nomatch e
  | _ :: _, [], _, _, e => nomatch e
  | y :: b1, z :: h1, b2, h2, e => by
    show F.K.add y (F.K.mul c z) :: aff F (b1 ++ b2) c (h1 ++ h2) = F.K.add y (F.K.mul c z) :: (aff F b1 c h1 ++ aff F b2 c h2)
    rw [aff_app c b1 h1 b2 h2 (Nat.succ.inj e)]

/-- Every line of points of length m carries a polynomial of degree ≤ D. -/
def LineLow (D m : Nat) (g : List R → R) : Prop :=
  ∀ x h : List R, x.length = m → h.length = m → ∃ p : List R, p.length ≤ D + 1 ∧ ∀ a, g (aff F x a h) = ev F.K p a

/-- g on points of length m, zero elsewhere. -/
def gT (m : Nat) (g : List R → R) (x : List R) : R :=
  match Nat.decEq x.length m with
  | isTrue _ => g x
  | isFalse _ => F.K.zero

theorem gT_eq (m : Nat) (g : List R → R) (x : List R) (hx : x.length = m) : gT F m g x = g x := by
  unfold gT
  cases hd : Nat.decEq x.length m with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hx hn

theorem gT_ne (m : Nat) (g : List R → R) (x : List R) (hx : x.length = m → False) : gT F m g x = F.K.zero := by
  unfold gT
  cases hd : Nat.decEq x.length m with
  | isTrue e => exact absurd e hx
  | isFalse _ => rfl

theorem axlow_of_line (D m : Nat) (g : List R → R) (hL : LineLow F D m g) :
    ∀ (k : Nat) (pre : List R) (φ : List R → R), pre.length + k = m → (∀ xr, φ xr = gT F m g (pre ++ xr)) →
      AxLow F D k φ
  | 0, _, _, _, _ => trivial
  | k + 1, pre, φ, hl, hφ => by
    refine ⟨fun xr => ?_, fun a => axlow_of_line D m g hL k (pre ++ [a]) (fun xr => φ (a :: xr)) ?_ (fun xr => ?_)⟩
    · cases hk : Nat.decEq xr.length k with
      | isTrue e =>
        have lx : (pre ++ (F.K.zero :: xr)).length = m := by
          rw [len_app]; show pre.length + (xr.length + 1) = m; rw [e]; exact hl
        have lh : (zl F pre ++ (F.K.one :: zl F xr)).length = m := by
          rw [len_app, len_zl]; show pre.length + ((zl F xr).length + 1) = m; rw [len_zl, e]; exact hl
        match hL _ _ lx lh with
        | ⟨p, hp, hv⟩ =>
          refine ⟨p, hp, fun a => ?_⟩
          have ea : aff F (pre ++ (F.K.zero :: xr)) a (zl F pre ++ (F.K.one :: zl F xr)) = pre ++ (a :: xr) := by
            rw [aff_app F a pre (zl F pre) _ _ (len_zl F pre).symm, aff_zero, aff_axis]
          have la : (pre ++ (a :: xr)).length = m := by
            rw [len_app]; show pre.length + (xr.length + 1) = m; rw [e]; exact hl
          rw [hφ, gT_eq F m g _ la, ← ea]
          exact hv a
      | isFalse ne =>
        refine ⟨[], Nat.zero_le _, fun a => ?_⟩
        rw [hφ, gT_ne F m g _ (fun e2 => by
          rw [len_app] at e2
          have e3 : pre.length + (xr.length + 1) = pre.length + (k + 1) := e2.trans hl.symm
          exact ne (Nat.succ.inj (add_cancel _ _ _ e3)))]
        rfl
    · rw [len_app]
      show pre.length + 1 + k = m
      rw [Nat.add_right_comm]; exact hl
    · show φ (a :: xr) = gT F m g ((pre ++ [a]) ++ xr)
      rw [app_assoc]; exact hφ (a :: xr)

/-- **Low on every line ⇒ one polynomial.** -/
theorem line_low_poly (D : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = D + 1) (m : Nat) (g : List R → R)
    (hL : LineLow F D m g) : ∃ P : MP R m, DegLe D m P ∧ ∀ x : List R, x.length = m → g x = evM F.K m P x :=
  match axis_poly F D nd hd hn m (gT F m g) (axlow_of_line F D m g hL m [] (gT F m g) (Nat.zero_add m) (fun _ => rfl)) with
  | ⟨P, hP, hv⟩ => ⟨P, hP, fun x hx => (gT_eq F m g x hx).symm.trans (hv x hx)⟩

/-- **The decoded function is a polynomial of degree ≤ D in each variable.** -/
theorem gdec_poly (D K : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (hT : Bd F ts f m * (K + 1) + F.els.length * Bd F ts f m < (K + 1) * (chL F m).length)
    (hAK : 2 * K + (D + 1) ≤ F.els.length) :
    ∃ P : MP R m, DegLe D m P ∧ ∀ x : List R, x.length = m → gdec F ts f m x = evM F.K m P x :=
  line_low_poly F D ts hd hn m (gdec F ts f m) (fun x h hx hh =>
    match line_dec F D K ts hd hn f m x h hx hh hT hAK with
    | ⟨p, hp, hv⟩ => ⟨p, hp, fun a => hv a (F.comp a)⟩)

end LibAccGdecPoly

#print axioms LibAccGdecPoly.len_app
#print axioms LibAccGdecPoly.app_assoc
#print axioms LibAccGdecPoly.add_cancel
#print axioms LibAccGdecPoly.aff_app
#print axioms LibAccGdecPoly.gT_eq
#print axioms LibAccGdecPoly.gT_ne
#print axioms LibAccGdecPoly.axlow_of_line
#print axioms LibAccGdecPoly.line_low_poly
#print axioms LibAccGdecPoly.gdec_poly
