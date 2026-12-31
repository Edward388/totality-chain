/-
  T85. found/GoedelBridge — Gödel's incompleteness theorems, linked from the
  user's existing formalization (found/NoSelfVerify.lean, a copy of
  the user's NoSelfVerify.lean; the original is untouched): Löb, Gödel I
  and II for any proof system with K, S, the derivability conditions and a
  diagonal sentence, plus the type-level diagonal results.
  Bridge (short): the same Löb principle appears on both sides of the
  provability-logic line —
    syntax  (NoSelfVerify.loeb: ⊢ □b → b  ⟹  ⊢ b)
    frames  (T137 GL: transitive + conversely well-founded ⟹ Löb valid),
  and Gödel II is Löb at b = ⊥.
  found/NoSelfVerify.lean is the axiom-free version of the user's file (same
  statements; Classical.em in cantor_inj replaced by the constructive
  diagonal, simp by Bool case splits); the verbatim copy is kept, unbuilt, in
  work/open/axiom_ref/NoSelfVerify.lean.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NoSelfVerify
import found.GL

namespace Found

namespace GoedelBridge

theorem loeb_both :
    (∀ (T : NoSelfVerify.ProvSys) (b : T.S), T.Pr (T.imp (T.box b) b) → T.Pr b) ∧
    (∀ {W : Type} (R : W → W → Prop), Modal.Trans R → Modal.CWF R → Modal.LobValid R) :=
  ⟨NoSelfVerify.loeb, fun R ht hw => Modal.lob_of_frame R ht hw⟩

/-- Gödel II as Löb at ⊥ -/
theorem goedel2_from_loeb (T : NoSelfVerify.ProvSys) (hc : ¬ T.Pr T.bot) :
    ¬ T.Pr (T.imp (T.box T.bot) T.bot) :=
  fun h => hc (NoSelfVerify.loeb T T.bot h)

end GoedelBridge

end Found

#print axioms NoSelfVerify.loeb
#print axioms NoSelfVerify.goedel1
#print axioms NoSelfVerify.goedel2
#print axioms NoSelfVerify.model_consistent
#print axioms NoSelfVerify.model_no_self_verify
#print axioms NoSelfVerify.no_truth_inside
#print axioms NoSelfVerify.tower_never_closes
#print axioms NoSelfVerify.cantor_inj
#print axioms NoSelfVerify.lean_types_not_inside_lean
#print axioms NoSelfVerify.no_code_of_all_types
#print axioms NoSelfVerify.no_self_checker
#print axioms NoSelfVerify.not_every_map_coded
#print axioms Found.GoedelBridge.loeb_both
#print axioms Found.GoedelBridge.goedel2_from_loeb
