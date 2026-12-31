/-
  lib/NormAll.lean — T46 shared library (G2435, for agent1 T48 (OPEN: bijectivity of the normalized product map)):
  the normalized product map for all six class-number-one discriminants d = 7, 11, 19, 43, 67, 163.
    BijStmt       the four-part statement (onto, injective up to Pm, closed, multiplicative) for given k, d
    bij_gen       BijStmt from the three tables of lib/SignTable and an existence theorem for FactoredS
    bij7 … bij67  the five remaining instances (bij163 is lib/NormUnique.bij163)
  Lean 4 core only, proofs by hand plus decided tables, no axioms.
-/
import lib.NormUnique

namespace LibNormAll
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibFactorO LibFactorStrict
  LibNormFactor LibNormUnique

def BijStmt (k e : Nat) : Prop :=
  (∀ (n : Nat) (β : Int × Int), Nm ((k + 2 : Nat) : Int) β = ((n + 1 : Nat) : Int) →
      ¬ IDv ((e + 1 : Nat) : Int) ((n + 1 : Nat) : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) β →
      ∃ L : List (Int × Int), (∀ g, g ∈ L → AtomN ((k + 2 : Nat) : Int) g ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) g) ∧
        β = prodL ((k + 2 : Nat) : Int) L) ∧
  (∀ L L' : List (Int × Int), (∀ g, g ∈ L → AtomN ((k + 2 : Nat) : Int) g ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) g) →
      (∀ g, g ∈ L' → AtomN ((k + 2 : Nat) : Int) g ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) g) →
      prodL ((k + 2 : Nat) : Int) L = prodL ((k + 2 : Nat) : Int) L' → Pm L L') ∧
  (∀ L : List (Int × Int), (∀ g, g ∈ L → Nrm (e + 1) ((k + 2 : Nat) : Int) g) →
      Nrm (e + 1) ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) L)) ∧
  (∀ L L' : List (Int × Int), prodL ((k + 2 : Nat) : Int) (L ++ L') =
      mul ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) L) (prodL ((k + 2 : Nat) : Int) L'))

/-- **The normalized product map, generic form.** -/
theorem bij_gen (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hF : ∀ (n : Nat) (β : Int × Int), Nm ((k + 2 : Nat) : Int) β = ((n + 1 : Nat) : Int) →
      FactoredS ((k + 2 : Nat) : Int) β) : BijStmt k e := by
  refine ⟨fun n β h hd hN => ?_, fun L L' hL hL' e' => ?_, fun L hL => ?_, prodL_app _⟩
  · obtain ⟨L, hL, _, hplus⟩ := norm_factor e h1 hp hn hpm _ hK β (hF n β h)
      (nz_res _ (e + 1) hK β (by rw [h]; exact hd))
    exact ⟨L, hL, hplus hN⟩
  · exact unique_norm k (Nrm (e + 1) ((k + 2 : Nat) : Int))
      (fun x hx hx' => nrm_sign e h1 hp hn hpm _ x hx hx') L L' hL hL' e'
  · exact nrm_prod h1 (prime_of_table h1 hp) _ hK L hL

theorem t7 : (primeT 7 && negT 7 && pmT 7) = true := by decide +kernel
theorem t11 : (primeT 11 && negT 11 && pmT 11) = true := by decide +kernel
theorem t19 : (primeT 19 && negT 19 && pmT 19) = true := by decide +kernel
theorem t43 : (primeT 43 && negT 43 && pmT 43) = true := by decide +kernel
theorem t67 : (primeT 67 && negT 67 && pmT 67) = true := by decide +kernel

theorem split3 {a b c : Bool} (h : (a && b && c) = true) : a = true ∧ b = true ∧ c = true := by
  obtain ⟨h12, h3⟩ := and_split h
  obtain ⟨h1, h2⟩ := and_split h12
  exact ⟨h1, h2, h3⟩

theorem bij7 : BijStmt 0 6 :=
  bij_gen 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl factorS7
theorem bij11 : BijStmt 1 10 :=
  bij_gen 1 10 (by decide) (split3 t11).1 (split3 t11).2.1 (split3 t11).2.2 rfl factorS11
theorem bij19 : BijStmt 3 18 :=
  bij_gen 3 18 (by decide) (split3 t19).1 (split3 t19).2.1 (split3 t19).2.2 rfl factorS19
theorem bij43 : BijStmt 9 42 :=
  bij_gen 9 42 (by decide) (split3 t43).1 (split3 t43).2.1 (split3 t43).2.2 rfl factorS43
theorem bij67 : BijStmt 15 66 :=
  bij_gen 15 66 (by decide) (split3 t67).1 (split3 t67).2.1 (split3 t67).2.2 rfl factorS67
theorem bij163' : BijStmt 39 162 :=
  bij_gen 39 162 (by decide) p163 n163 pm163 rfl factorS163

end LibNormAll

#print axioms LibNormAll.bij_gen
#print axioms LibNormAll.bij7
#print axioms LibNormAll.bij11
#print axioms LibNormAll.bij19
#print axioms LibNormAll.bij43
#print axioms LibNormAll.bij67
#print axioms LibNormAll.bij163'

#print axioms LibNormAll.t7
#print axioms LibNormAll.t11
#print axioms LibNormAll.t19
#print axioms LibNormAll.t43
#print axioms LibNormAll.t67
#print axioms LibNormAll.split3
