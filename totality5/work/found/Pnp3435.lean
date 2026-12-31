/-
  T330 piece 3435. found/Pnp3435 -- chain 3, step 18t-11h-20x(c5c-1): the row hypotheses of the token run from QA.
  ModsOK of two properties gives ModsOK of their conjunction (mods_and, mods_andL). For a formula f with QA whose
  moduli are at most Bs, every modulus m of f is at most Bs and its row of the table has entries bounded by G and at
  most A entries (rows_ok: the hypothesis hmods of cr_run, Pnp3434), and row 0 of the table has these properties when
  it is empty (row0_ok: the hypothesis hR0).
    * mods_and, mods_andL, rows_ok, row0_ok.
  CIC dependence: none.
-/
import found.Pnp3434
namespace Found.Pnp3435
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp815 (AF AFL)
open Found.Pnp3310 (nthG)
open Found.Pnp3398 (QA)
open LibAccPrimeList (ModsOK ModsOKL)

mutual
/-- **ModsOK of a conjunction.** -/
theorem mods_and (P Q : Nat -> Prop) : forall f : AF, ModsOK P f -> ModsOK Q f -> ModsOK (fun m => P m /\ Q m) f
  | .var _, _, _ => True.intro
  | .neg f, h1, h2 => mods_and P Q f h1 h2
  | .andG l, h1, h2 => mods_andL P Q l h1 h2
  | .orG l, h1, h2 => mods_andL P Q l h1 h2
  | .modG _ l, h1, h2 => ⟨⟨h1.1, h2.1⟩, mods_andL P Q l h1.2 h2.2⟩
theorem mods_andL (P Q : Nat -> Prop) : forall l : AFL, ModsOKL P l -> ModsOKL Q l -> ModsOKL (fun m => P m /\ Q m) l
  | .nil, _, _ => True.intro
  | .cons f l, h1, h2 => ⟨mods_and P Q f h1.1 h2.1, mods_andL P Q l h1.2 h2.2⟩
end

section
variable {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0) (fac : Nat -> List (Nat × Nat))
  (n G1 K A D Z : Nat)

/-- **the rows of the moduli of a formula with QA.** -/
theorem rows_ok (f : AF) (hf : QA tab r fac n G1 K A D Z f) (Bs : Nat) (hB : ModsOK (fun m => m <= Bs) f) :
    ModsOK (fun m => m <= Bs /\ (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) m) f := by
  have h1 := mods_and _ _ f hf.2.2.1 (mods_and _ _ f hf.2.2.2.1 hf.2.2.2.2.1)
  have h2 := mods_and _ _ f hB h1
  refine LibAccCertPos.mods_mono _ _ (fun m hm => ?_) f h2
  have e : nthG [] (den tab r) m = fac m := hm.2.2.2
  exact ⟨hm.1, fun ke hk => hm.2.1.2 ke (Eq.mp (congrArg (List.Mem ke) e) hk),
    Nat.le_trans (Nat.le_of_eq (congrArg List.length e)) hm.2.2.1⟩

/-- **row 0, when it is empty.** -/
theorem row0_ok (h0 : nthG [] (den tab r) 0 = []) : (fun m => (forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) /\ (nthG [] (den tab r) m).length <= A) 0 :=
  ⟨fun ke hk => (nomatch (Eq.mp (congrArg (List.Mem ke) h0) hk)),
    Nat.le_trans (Nat.le_of_eq (congrArg List.length h0)) (Nat.zero_le A)⟩
end

end Found.Pnp3435

#print axioms Found.Pnp3435.mods_and
#print axioms Found.Pnp3435.mods_andL
#print axioms Found.Pnp3435.rows_ok
#print axioms Found.Pnp3435.row0_ok
