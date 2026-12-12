/-
  ym/SideRules — T45C-g7d step 5c: the plane, lower and upper links of the torus time reflection.  For a link at
  time t in direction μ:  plane = space-like at t = 0 or t = H;  lower = time-like with t < H, or space-like with
  0 < t < H;  upper = time-like with H ≤ t, or space-like with H < t.  The side lists satisfy the hypotheses of
  RPPoly.rp_subst: the plane is disjoint from lower ∪ upper, lower is disjoint from upper, and lower, upper ⊆ LR.
    zipR, zipR_app, zipR_upto, zipR_sideL   elementwise relations of side lists
    sP, sL, sR, sLR                         the rules
    dPLR, dLR, cL, cR                       the hypotheses of rp_subst
  Lean 4 core only, no axioms.
-/
import ym.Sides

namespace SideRules

open Seeds Sides

/-- an elementwise relation of two boolean lists of the same length -/
def zipR (r : Bool → Bool → Prop) : List Bool → List Bool → Prop
  | [], [] => True
  | a :: x, b :: y => r a b ∧ zipR r x y
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem zipR_app (r : Bool → Bool → Prop) : ∀ a b c d : List Bool, zipR r a b → zipR r c d → zipR r (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h
  | _ :: a, _ :: b, c, d, h, hcd => ⟨h.1, zipR_app r a b c d h.2 hcd⟩

theorem zipR_upto (r : Bool → Bool → Prop) (f g : Nat → List Bool) (h : ∀ x, zipR r (f x) (g x)) :
    ∀ k n, zipR r (upto f k n) (upto g k n)
  | _, 0 => trivial
  | k, n + 1 => zipR_app r _ _ _ _ (h k) (zipR_upto r f g h (k + 1) n)

/-- **pointwise related rules give related side lists** -/
theorem zipR_sideL (r : Bool → Bool → Prop) (s1 s2 : Nat → Nat → Bool) (h : ∀ t μ, r (s1 t μ) (s2 t μ)) (H : Nat) :
    zipR r (sideL s1 H) (sideL s2 H) :=
  zipR_upto r _ _ (fun t => zipR_upto r _ _ (fun _ => zipR_upto r _ _ (fun _ => zipR_upto r _ _ (fun _ =>
    zipR_upto r (fun μ => [s1 t μ]) (fun μ => [s2 t μ]) (fun μ => ⟨h t μ, trivial⟩) 0 4) 0 _) 0 _) 0 _) 0 _

theorem disj_of_zipR : ∀ S T : List Bool, zipR (fun a b => ¬ (a = true ∧ b = true)) S T → Factor.disjM S T
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: S, _ :: T, h => ⟨h.1, disj_of_zipR S T h.2⟩

theorem nth_of_zipR : ∀ (S T : List Bool) (l : Nat), zipR (fun a b => a = true → b = true) S T →
    nthB S l = true → nthB T l = true
  | [], [], _, _, h => h
  | [], _ :: _, _, hz, _ => False.elim hz
  | _ :: _, [], _, hz, _ => False.elim hz
  | _ :: _, _ :: _, 0, hz, h => hz.1 h
  | _ :: S, _ :: T, l + 1, hz, h => nth_of_zipR S T l hz.2 h

/-! ## the rules -/

def sP (H t μ : Nat) : Bool := !(Nat.beq μ 0) && (Nat.beq t 0 || Nat.beq t H)
def sL (H t μ : Nat) : Bool := (Nat.beq μ 0 && Nat.blt t H) || (!(Nat.beq μ 0) && !(Nat.beq t 0) && Nat.blt t H)
def sR (H t μ : Nat) : Bool := (Nat.beq μ 0 && !(Nat.blt t H)) || (!(Nat.beq μ 0) && !(Nat.blt t H) && !(Nat.beq t H))
def sLR (H t μ : Nat) : Bool := sL H t μ || sR H t μ

theorem tH_lt (H t : Nat) (h : Nat.beq t H = true) : Nat.blt t H = false := by
  rw [SMatLook.beq_t h]; exact HaarSwap.blt_f (Nat.le_refl H)

theorem t0_lt (H t : Nat) (h0 : Nat.beq t 0 = true) (hH : Nat.beq t H = false) : Nat.blt t H = true := by
  have e : t = 0 := SMatLook.beq_t h0
  rw [e] at hH ⊢
  cases H with
  | zero => exact Bool.noConfusion hH
  | succ H => exact HaarSwap.blt_t (Nat.succ_pos H)

theorem rule_PLR (H t μ : Nat) : ¬ (sP H t μ = true ∧ sLR H t μ = true) := by
  have f1 : Nat.beq t H = true → Nat.blt t H = false := tH_lt H t
  have f2 : Nat.beq t 0 = true → Nat.beq t H = false → Nat.blt t H = true := t0_lt H t
  revert f1 f2
  unfold sP sLR sL sR
  generalize Nat.beq μ 0 = a
  generalize Nat.blt t H = b
  generalize Nat.beq t 0 = c
  generalize Nat.beq t H = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem rule_LR (H t μ : Nat) : ¬ (sL H t μ = true ∧ sR H t μ = true) := by
  unfold sL sR
  generalize Nat.beq μ 0 = a
  generalize Nat.blt t H = b
  generalize Nat.beq t 0 = c
  generalize Nat.beq t H = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem dPLR (H : Nat) : Factor.disjM (sideL (sP H) H) (sideL (sLR H) H) :=
  disj_of_zipR _ _ (zipR_sideL _ _ _ (rule_PLR H) H)

theorem dLR (H : Nat) : Factor.disjM (sideL (sL H) H) (sideL (sR H) H) :=
  disj_of_zipR _ _ (zipR_sideL _ _ _ (rule_LR H) H)

theorem cL (H : Nat) : ∀ l, nthB (sideL (sL H) H) l = true → nthB (sideL (sLR H) H) l = true :=
  fun l => nth_of_zipR _ _ l (zipR_sideL _ _ _ (fun t μ (h : sL H t μ = true) => by
    show (sL H t μ || sR H t μ) = true; rw [h]; rfl) H)

theorem cR (H : Nat) : ∀ l, nthB (sideL (sR H) H) l = true → nthB (sideL (sLR H) H) l = true :=
  fun l => nth_of_zipR _ _ l (zipR_sideL _ _ _ (fun t μ (h : sR H t μ = true) => by
    show (sL H t μ || sR H t μ) = true; rw [h]; cases sL H t μ <;> rfl) H)

end SideRules

#print axioms SideRules.zipR_app
#print axioms SideRules.zipR_upto
#print axioms SideRules.zipR_sideL
#print axioms SideRules.disj_of_zipR
#print axioms SideRules.nth_of_zipR
#print axioms SideRules.tH_lt
#print axioms SideRules.t0_lt
#print axioms SideRules.rule_PLR
#print axioms SideRules.rule_LR
#print axioms SideRules.dPLR
#print axioms SideRules.dLR
#print axioms SideRules.cL
#print axioms SideRules.cR
