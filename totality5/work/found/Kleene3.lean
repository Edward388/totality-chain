/-
  T140. found/Kleene3 — strong Kleene three-valued logic K3 as a point:
  the same three-valued tables as LP (T70, reused), with designated set {1}
  instead of {½, 1}.

  * K3 has no tautologies: the all-½ valuation keeps every formula at ½.
  * K3 is explosive (p, ¬p ⊨ q), unlike LP.
  * The line K3 ↔ LP: φ ⊨_K3 ψ  ⟺  ¬ψ ⊨_LP ¬φ (designation duality),
    constructively, by cases on the three values.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Paracons

namespace Found

namespace Para

def DesK (x : T3) : Prop := x = .o

theorem half_closed : (φ : LF) → lval (fun _ => .h) φ = .h
  | .var _ => rfl
  | .neg a => by rw [lval, half_closed a]; rfl
  | .and a b => by rw [lval, half_closed a, half_closed b]; rfl
  | .or a b => by rw [lval, half_closed a, half_closed b]; rfl

/-- K3 has no tautologies -/
theorem k3_no_tautology (φ : LF) : ¬ ∀ v, DesK (lval v φ) :=
  fun h => T3.noConfusion ((half_closed φ).symm.trans (h (fun _ => .h)))

/-- K3 is explosive: no valuation designates both p and ¬p -/
theorem k3_explosive (v : Nat → T3) (p : LF) (h1 : DesK (lval v p)) (h2 : DesK (lval v (.neg p))) : False := by
  unfold DesK at h1 h2
  rw [lval, h1] at h2
  exact T3.noConfusion h2

def EntK (φ ψ : LF) : Prop := ∀ v, DesK (lval v φ) → DesK (lval v ψ)
def EntLP (φ ψ : LF) : Prop := ∀ v, Des (lval v φ) → Des (lval v ψ)

theorem des_neg_iff (x : T3) : Des (lneg x) ↔ ¬ DesK x := by
  cases x
  · exact ⟨fun _ e => T3.noConfusion e, fun _ e => T3.noConfusion e⟩
  · exact ⟨fun _ e => T3.noConfusion e, fun _ e => T3.noConfusion e⟩
  · exact ⟨fun h _ => h rfl, fun h _ => h rfl⟩

theorem desK_dec (x : T3) : DesK x ∨ ¬ DesK x := by
  cases x
  · exact Or.inr (fun e => T3.noConfusion e)
  · exact Or.inr (fun e => T3.noConfusion e)
  · exact Or.inl rfl

/-- designation duality: φ ⊨_K3 ψ ⟺ ¬ψ ⊨_LP ¬φ -/
theorem k3_lp_dual (φ ψ : LF) : EntK φ ψ ↔ EntLP (.neg ψ) (.neg φ) :=
  ⟨fun h v hn => (des_neg_iff _).mpr (fun hφ => (des_neg_iff _).mp hn (h v hφ)),
   fun h v hφ => (desK_dec (lval v ψ)).elim id
     (fun nψ => ((des_neg_iff _).mp (h v ((des_neg_iff _).mpr nψ)) hφ).elim)⟩

end Para

end Found

#print axioms Found.Para.half_closed
#print axioms Found.Para.k3_no_tautology
#print axioms Found.Para.k3_explosive
#print axioms Found.Para.k3_lp_dual
#print axioms Found.Para.des_neg_iff
#print axioms Found.Para.desK_dec
