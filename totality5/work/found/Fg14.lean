/-
  T185 (Fagin: NP = ESO), part 14. found/Fg14 — the tableau sentence is
  first-order definable over the expanded structure: it is built from
  definable pieces by the environment combinators.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg13

namespace Found

namespace Fg

open Gt

section H

variable {lens : List Nat}

theorem defFE_of {P Q : FStr → List (List Nat) → Prop} (hP : DefFE lens P) (h : ∀ B env, P B env ↔ Q B env) :
    DefFE lens Q := defFE_congr h hP

theorem defFE_allTu (k : Nat) {P : FStr → List (List Nat) → Prop} (hP : DefFE (k :: lens) P) :
    DefFE lens (fun B env => ∀ x, TabP.Tu B k x → P B (x :: env)) :=
  defFE_congr (fun _ _ => ⟨fun h x hx => h x hx.1 hx.2, fun h x hl hd => h x ⟨hl, hd⟩⟩) (defFE_all k hP)

theorem defFE_exTu (k : Nat) {P : FStr → List (List Nat) → Prop} (hP : DefFE (k :: lens) P) :
    DefFE lens (fun B env => ∃ x, TabP.Tu B k x ∧ P B (x :: env)) :=
  defFE_congr (fun _ _ => ⟨fun ⟨x, hl, hd, h⟩ => ⟨x, ⟨hl, hd⟩, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx.1, hx.2, h⟩⟩) (defFE_ex k hP)

theorem defFE_imp (Kc : CP.Classical') {P Q : FStr → List (List Nat) → Prop} (hP : DefFE lens P) (hQ : DefFE lens Q) :
    DefFE lens (fun B env => P B env → Q B env) := defF_imp hP hQ Kc

theorem defFE_iff (Kc : CP.Classical') {P Q : FStr → List (List Nat) → Prop} (hP : DefFE lens P) (hQ : DefFE lens Q) :
    DefFE lens (fun B env => P B env ↔ Q B env) :=
  defFE_congr (fun _ _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.1, h.2⟩⟩)
    (defFE_and (defFE_imp Kc hP hQ) (defFE_imp Kc hQ hP))

theorem defFE_dec (p : Prop) [h : Decidable p] : DefFE lens (fun _ _ => p) :=
  match h with
  | isTrue hp => defFE_congr (fun _ _ => ⟨fun _ => hp, fun _ => trivial⟩) (defFE_true lens)
  | isFalse hn => defFE_congr (fun _ _ => ⟨fun h => h.elim, fun h => hn h⟩) (defFE_false lens)

theorem defFE_R1 (j a : Nat) : DefFE lens (fun B env => TabP.R1 B j (envAt env a)) := defFE_rel lens j [a]

theorem defFE_R2 (j a b : Nat) : DefFE lens (fun B env => TabP.R2 B j (envAt env a) (envAt env b)) :=
  defFE_rel lens j [a, b]

theorem defFE_eqtSel (a b c : Nat) :
    DefFE lens (fun B env => TabP.Eqt B (envAt env a) (appG (envAt env b) (appG (envAt env c) []))) :=
  defF_congr (fun B w => by
    show _ ↔ TupEq B (fun x => x) (envAt (readEnvL w lens) a) (selE (readEnvL w lens) [b, c])
    rw [← read_idx, ← read_sel]; exact tupEq_map B w _ _) (defF_tupEq (idxL lens a) (selI lens [b, c]))

end H

namespace TabP

variable (P : TabP) (Kc : CP.Classical')

include Kc in
theorem def_COrd : DefFE [] (fun B _ => P.COrd B) := by
  have h := defFE_allTu (lens := []) 1 (defFE_allTu 1 (defFE_allTu 1
    (defFE_and (defFE_neg (defFE_R2 P.iLT 2 2))
      (defFE_and (defFE_imp Kc (defFE_R2 P.iLT 2 1) (defFE_imp Kc (defFE_R2 P.iLT 1 0) (defFE_R2 P.iLT 2 0)))
        (defFE_or (defFE_R2 P.iLT 2 1) (defFE_or (defFE_tupEq _ 2 1) (defFE_R2 P.iLT 1 2)))))))
  exact defFE_of h (fun _ _ => Iff.rfl)

/-- Unary at environment index a, in any environment -/
theorem def_Unary {lens : List Nat} (a : Nat) : DefFE lens (fun B env => P.Unary B (envAt env a)) :=
  defFE_exTu P.e (defFE_exTu 1 (defFE_and (defFE_allMin P.iLT _ 1) (defFE_eqtSel (a + 2) 1 0)))

theorem def_UnaryLast {lens : List Nat} (a : Nat) : DefFE lens (fun B env => P.UnaryLast B (envAt env a)) :=
  defFE_exTu P.e (defFE_exTu 1 (defFE_and (defFE_allMin P.iLT _ 1)
    (defFE_and (defFE_allMax P.iLT _ 0) (defFE_eqtSel (a + 2) 1 0))))

include Kc in
theorem def_CLay : DefFE [] (fun B _ => P.CLay B) := by
  have h1 := defFE_allTu (lens := []) P.d (defFE_iff Kc (defFE_R1 (P.iSp 0) 0)
    (defFE_exTu P.d (defFE_and (P.def_UnaryLast 0) (defFE_tupSucc P.iLT _ 0 1))))
  have h2 := defFE_bigAnd (lens := []) (fun i => defFE_allTu (P.ar i) (defFE_allTu P.d (defFE_iff Kc
    (defFE_R2 (P.iBp i) 1 0)
    (defFE_or (defFE_and (defFE_allMin P.iLT _ 1) (defFE_exTu P.d (defFE_and (defFE_R1 (P.iSp i) 0)
        (defFE_tupSucc P.iLT _ 0 1))))
      (defFE_exTu (P.ar i) (defFE_exTu P.d (defFE_and (defFE_tupSucc P.iLT _ 1 3)
        (defFE_and (defFE_R2 (P.iBp i) 1 0) (defFE_tupSucc P.iLT _ 0 2))))))))) P.m
  have h3 := defFE_bigAnd (lens := []) (fun i => defFE_imp Kc (defFE_dec (i + 1 < P.m))
    (defFE_allTu P.d (defFE_iff Kc (defFE_R1 (P.iSp (i + 1)) 0)
      (defFE_exTu (P.ar i) (defFE_exTu P.d (defFE_and (defFE_allMax P.iLT _ 1)
        (defFE_and (defFE_R2 (P.iBp i) 1 0) (defFE_tupSucc P.iLT _ 0 2)))))))) P.m
  exact defFE_of (defFE_and h1 (defFE_and h2 h3)) (fun _ _ => ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun i hi => c i
      (Nat.lt_of_succ_lt hi) hi⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun i _ hi => c i hi⟩⟩)

theorem def_InitSym {lens : List Nat} (a k : Nat) : DefFE lens (fun B env => P.InitSym B a (envAt env k)) :=
  defFE_or (defFE_and (defFE_dec (a = 3)) (P.def_Unary k))
    (defFE_or (defFE_and (defFE_dec (a = 4)) (defFE_bigOr (fun i => defFE_R1 (P.iSp i) k) P.m))
      (defFE_or (defFE_bigOr (fun i => defFE_exTu (P.ar i) (defFE_and (defFE_R2 (P.iBp i) 0 (k + 1))
          (defFE_or (defFE_and (defFE_dec (a = 2)) (defFE_R1 i 0))
            (defFE_and (defFE_dec (a = 1)) (defFE_neg (defFE_R1 i 0)))))) P.m)
        (defFE_and (defFE_dec (a = 0)) (defFE_and (defFE_neg (P.def_Unary k))
          (defFE_and (defFE_bigAnd (fun i => defFE_neg (defFE_R1 (P.iSp i) k)) P.m)
            (defFE_bigAnd (fun i => defFE_neg (defFE_exTu (P.ar i) (defFE_R2 (P.iBp i) 0 (k + 1)))) P.m))))))

include Kc in
theorem def_CInit : DefFE [] (fun B _ => P.CInit B) := by
  have h := defFE_allTu (lens := []) P.d (defFE_imp Kc (defFE_allMin P.iLT _ 0)
    (defFE_and (defFE_R1 (P.iSt P.M.q0) 0) (defFE_and (defFE_R2 P.iHd 0 0)
      (defFE_allTu P.d (defFE_bigAnd (fun a => defFE_iff Kc (defFE_R2 (P.iTb a) 1 0) (P.def_InitSym a 0)) P.G)))))
  exact defFE_of h (fun _ _ => Iff.rfl)

include Kc in
theorem def_CUniq : DefFE [] (fun B _ => P.CUniq B) := by
  have hq1 := defFE_bigOr (lens := [P.d]) (fun q => defFE_R1 (P.iSt q) 0) P.Qn
  have hq2 := defFE_bigAnd (lens := [P.d]) (fun q => defFE_bigAnd (fun q' => defFE_imp Kc (defFE_R1 (P.iSt q) 0)
    (defFE_imp Kc (defFE_R1 (P.iSt q') 0) (defFE_dec (q = q')))) P.Qn) P.Qn
  have hh1 := defFE_exTu (lens := [P.d]) P.d (defFE_R2 P.iHd 1 0)
  have hh2 := defFE_allTu (lens := [P.d]) P.d (defFE_allTu P.d (defFE_imp Kc (defFE_R2 P.iHd 2 1)
    (defFE_imp Kc (defFE_R2 P.iHd 2 0) (defFE_tupEq _ 1 0))))
  have hs := defFE_allTu (lens := [P.d]) P.d (defFE_and (defFE_bigOr (fun a => defFE_R2 (P.iTb a) 1 0) P.G)
    (defFE_bigAnd (fun a => defFE_bigAnd (fun a' => defFE_imp Kc (defFE_R2 (P.iTb a) 1 0)
      (defFE_imp Kc (defFE_R2 (P.iTb a') 1 0) (defFE_dec (a = a')))) P.G) P.G))
  have h := defFE_allTu (lens := []) P.d (defFE_and hq1 (defFE_and hq2 (defFE_and hh1 (defFE_and hh2 hs))))
  exact defFE_of h (fun _ _ => Iff.rfl)

theorem def_MoveOK {lens : List Nat} (t' hh : Nat) : (b : Bool) →
    DefFE lens (fun B env => P.MoveOK B (envAt env t') (envAt env hh) b)
  | true => defFE_exTu P.d (defFE_and (defFE_tupSucc P.iLT _ (hh + 1) 0) (defFE_R2 P.iHd (t' + 1) 0))
  | false => defFE_or (defFE_and (defFE_allMin P.iLT _ hh) (defFE_R2 P.iHd t' hh))
      (defFE_exTu P.d (defFE_and (defFE_tupSucc P.iLT _ 0 (hh + 1)) (defFE_R2 P.iHd (t' + 1) 0)))

include Kc in
theorem def_Trans {lens : List Nat} (t t' : Nat) : DefFE lens (fun B env => P.Trans B (envAt env t) (envAt env t')) :=
  defFE_exTu P.d (defFE_and (defFE_R2 P.iHd (t + 1) 0)
    (defFE_and (defFE_bigOr (fun q => defFE_bigOr (fun a => defFE_and (defFE_R1 (P.iSt q) (t + 1))
        (defFE_and (defFE_R2 (P.iTb a) (t + 1) 0) (defFE_listOr (fun mv => defFE_and (defFE_R1 (P.iSt mv.1) (t' + 1))
          (defFE_and (defFE_R2 (P.iTb mv.2.1) (t' + 1) 0) (P.def_MoveOK (t' + 1) 0 mv.2.2))) (P.M.δ q a)))) P.G) P.Qn)
      (defFE_allTu P.d (defFE_or (defFE_tupEq _ 0 1) (defFE_bigAnd (fun a => defFE_iff Kc
        (defFE_R2 (P.iTb a) (t + 2) 0) (defFE_R2 (P.iTb a) (t' + 2) 0)) P.G)))))

include Kc in
theorem def_CTrans : DefFE [] (fun B _ => P.CTrans B) := by
  have h := defFE_allTu (lens := []) P.d (defFE_allTu P.d (defFE_imp Kc (defFE_tupSucc P.iLT _ 1 0)
    (defFE_or (defFE_R1 (P.iSt P.M.acc) 1) (P.def_Trans Kc 1 0))))
  exact defFE_of h (fun _ _ => Iff.rfl)

theorem def_CAcc : DefFE [] (fun B _ => P.CAcc B) := by
  have h := defFE_exTu (lens := []) P.d (defFE_R1 (P.iSt P.M.acc) 0)
  exact defFE_of h (fun _ _ => Iff.rfl)

include Kc in
/-- the tableau sentence is first-order -/
theorem def_Tab : DefFE [] (fun B _ => P.Tab B) :=
  defFE_and (P.def_COrd Kc) (defFE_and (P.def_CLay Kc) (defFE_and (P.def_CInit Kc) (defFE_and (P.def_CUniq Kc)
    (defFE_and (P.def_CTrans Kc) P.def_CAcc))))

end TabP

end Fg

end Found

#print axioms Found.Fg.defFE_iff
#print axioms Found.Fg.defFE_eqtSel
#print axioms Found.Fg.TabP.def_COrd
#print axioms Found.Fg.TabP.def_Unary
#print axioms Found.Fg.TabP.def_CLay
#print axioms Found.Fg.TabP.def_CInit
#print axioms Found.Fg.TabP.def_CUniq
#print axioms Found.Fg.TabP.def_CTrans
#print axioms Found.Fg.TabP.def_Tab
#print axioms Found.Fg.defFE_of
#print axioms Found.Fg.defFE_allTu
#print axioms Found.Fg.defFE_exTu
#print axioms Found.Fg.defFE_imp
#print axioms Found.Fg.defFE_dec
#print axioms Found.Fg.defFE_R1
#print axioms Found.Fg.defFE_R2
#print axioms Found.Fg.TabP.def_UnaryLast
#print axioms Found.Fg.TabP.def_InitSym
#print axioms Found.Fg.TabP.def_MoveOK
#print axioms Found.Fg.TabP.def_Trans
#print axioms Found.Fg.TabP.def_CAcc
