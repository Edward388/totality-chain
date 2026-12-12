/-
  T330 piece 920. found/Pnp920 -- the inner condition of Kannan's language as a Boolean test
  (route (a)-3: Q3 of Pnp917 is a conjunction of length comparisons, an index comparison and
  table equalities; its Boolean form Q3B is what a register-machine verifier evaluates).

  Q3B m L p q d' d is true iff Q3 m L p q d' d (q3B_iff); so KanS x is true iff some p makes
  every (q, d') have a d with Q3B true and has a true bit at the position of x (kan_q3B).
    * imp, Q3B; imp_true, and_true', eqL_false, eqL_true, beq_iff, ble_iff, blt_iff, q3B_iff, kan_q3B.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp917

namespace Found.Pnp920

open Found.Pnp9 (pow2)
open Found.Pnp17 (eqL eqL_refl eqL_eq)
open Found.Pnp679 (rdW)
open Found.Pnp760 (tabD)
open Found.Pnp775 (idxB tkL)
open Found.Pnp777 (KanS)
open Found.Pnp917 (Q3 kan_q3)

/-- Boolean implication. -/
def imp (a b : Bool) : Bool := !a || b

def Q3B (m L : Nat) (p q d' d : List Bool) : Bool :=
  Nat.beq p.length (pow2 m) &&
    (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p))
        (Nat.ble d.length L && eqL (tabD (fun _ => m) [] d) q)))

theorem imp_true (a b : Bool) : imp a b = true <-> (a = true -> b = true) := by
  cases a with
  | false => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | true => exact ⟨fun h _ => h, fun h => h rfl⟩

theorem and_true' (a b : Bool) : (a && b) = true <-> (a = true /\ b = true) := by
  cases a with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | true => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

theorem eqL_false (p q : List Bool) : (!(eqL p q)) = true <-> (p = q -> False) := by
  cases e : eqL p q with
  | false => exact ⟨fun _ h => (by rw [h, eqL_refl] at e; cases e), fun _ => rfl⟩
  | true => exact ⟨fun h => (by cases h), fun h => absurd (eqL_eq p q e) h⟩

theorem eqL_true (p q : List Bool) : eqL p q = true <-> p = q :=
  ⟨eqL_eq p q, fun h => by rw [h]; exact eqL_refl q⟩

theorem beq_iff (a b : Nat) : Nat.beq a b = true <-> a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Found.Pnp10.beq_refl b⟩

theorem ble_iff (a b : Nat) : Nat.ble a b = true <-> a <= b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem blt_iff (a b : Nat) : Nat.blt a b = true <-> a < b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem q3B_iff (m L : Nat) (p q d' d : List Bool) : Q3B m L p q d' d = true <-> Q3 m L p q d' d := by
  unfold Q3B Q3
  refine (and_true' _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h23⟩ := h
    obtain ⟨h2, h3⟩ := (and_true' _ _).1 h23
    refine ⟨(beq_iff _ _).1 h1, fun hl he => ?_, fun hq hlt => ?_⟩
    · exact (eqL_false _ _).1 ((imp_true _ _).1 h2 ((ble_iff _ _).2 hl)) he
    · have := (imp_true _ _).1 ((imp_true _ _).1 h3 ((beq_iff _ _).2 hq)) ((blt_iff _ _).2 hlt)
      obtain ⟨a, b⟩ := (and_true' _ _).1 this
      exact ⟨(ble_iff _ _).1 a, (eqL_true _ _).1 b⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(beq_iff _ _).2 h1, (and_true' _ _).2 ⟨(imp_true _ _).2 (fun hl => (eqL_false _ _).2
      (h2 ((ble_iff _ _).1 hl))), (imp_true _ _).2 (fun hq => (imp_true _ _).2 (fun hlt => ?_))⟩⟩
    obtain ⟨a, b⟩ := h3 ((beq_iff _ _).1 hq) ((blt_iff _ _).1 hlt)
    exact (and_true' _ _).2 ⟨(ble_iff _ _).2 a, (eqL_true _ _).2 b⟩

theorem kan_q3B (m Lf : Nat -> Nat) (x : List Bool)
    (h : pow2 (Lf x.length + 1) <= pow2 (pow2 (m x.length))) :
    KanS m Lf x = true <-> Exists fun p : List Bool => (forall q d' : List Bool, Exists fun d : List Bool =>
      Q3B (m x.length) (Lf x.length) p q d' d = true) /\ rdW p (idxB (tkL (m x.length) x)) = true :=
  (kan_q3 m Lf x h).trans ⟨fun hh => match hh with
      | ⟨p, hq, hr⟩ => ⟨p, fun q d' => match hq q d' with
        | ⟨d, hd⟩ => ⟨d, (q3B_iff _ _ p q d' d).2 hd⟩, hr⟩,
    fun hh => match hh with
      | ⟨p, hq, hr⟩ => ⟨p, fun q d' => match hq q d' with
        | ⟨d, hd⟩ => ⟨d, (q3B_iff _ _ p q d' d).1 hd⟩, hr⟩⟩

end Found.Pnp920

#print axioms Found.Pnp920.imp_true
#print axioms Found.Pnp920.and_true'
#print axioms Found.Pnp920.eqL_false
#print axioms Found.Pnp920.eqL_true
#print axioms Found.Pnp920.beq_iff
#print axioms Found.Pnp920.ble_iff
#print axioms Found.Pnp920.blt_iff
#print axioms Found.Pnp920.q3B_iff
#print axioms Found.Pnp920.kan_q3B
