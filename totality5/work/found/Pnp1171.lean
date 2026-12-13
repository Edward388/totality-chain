/-
  T330 piece 1171. found/Pnp1171 -- the register bounds S0of and cbOf are bounded by fixed monotone
  formulas in the program size (route (a)-2, PNP_MAP note 91 progress 8, step (s1): with
  n = |P| + costP P, every split P = p1 ++ ins :: p2 has |p1|, costP p1, costF (flds ins) <= n
  (Pnp1072 place_le), the effect field is at most costF of the fields, and the distance term cRE is
  monotone in its last argument; so S0of P <= |P| n and cbOf P w K S0 <= K (|P| tB S0 w n K)).

  sumS_le, sumK_le: a sum of bounded terms. eF_le, cRE_mono, cRest_le, term_le: one term.
  S0of_le, cbOf_le: the bounds.
    * mulS, sumS_le, sumK_le, eF_le, cRE_mono, cRest_le, term_le, S0of_le, cbOf_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1167
import found.Pnp1072

namespace Found.Pnp1171

open Found.Pnp774 (IIns)
open Found.Pnp843 (costF)
open Found.Pnp844 (flds)
open Found.Pnp847 (costP)
open Found.Pnp1018 (cRE)
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp1167 (sumS sumK S0of cbOf app_nilI app_assocI)

theorem mulS (r B : Nat) : (r + 1) * B = B + r * B := by lib_nat

theorem sumS_le (f : List IIns -> IIns -> Nat) (B : Nat) : forall (r acc : List IIns),
    (forall p1 i p2, r = p1 ++ i :: p2 -> f (acc ++ p1) i <= B) -> sumS f acc r <= r.length * B
  | [], _, _ => Nat.zero_le _
  | i :: r, acc, h => by
    show f acc i + sumS f (acc ++ [i]) r <= (r.length + 1) * B
    rw [mulS]
    have h0 : f acc i <= B := by
      have := h [] i r rfl
      rw [app_nilI acc] at this
      exact this
    have h1 : sumS f (acc ++ [i]) r <= r.length * B := sumS_le f B r (acc ++ [i]) (fun p1 j p2 e => by
      have := h (i :: p1) j p2 (by rw [e]; rfl)
      rw [app_assocI acc [i] p1]
      exact this)
    exact Nat.add_le_add h0 h1

theorem sumK_le (g : Nat -> Nat) (B : Nat) : forall K : Nat, (forall t, t < K -> g t <= B) -> sumK g K <= K * B
  | 0, _ => Nat.zero_le _
  | k + 1, h => by
    show sumK g k + g k <= (k + 1) * B
    rw [mulS, Nat.add_comm B]
    exact Nat.add_le_add (sumK_le g B k (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h k (Nat.lt_succ_self k))

theorem eF_le : forall ins : IIns, Found.Pnp1025.eF ins <= costF (flds ins)
  | .base (.push r _) => Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left r (Nat.succ_pos 11)) (Nat.le_add_right _ 10))
      (Nat.le_add_right _ _)
  | .base (.pop e _ _ _) => Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left e (Nat.succ_pos 11)) (Nat.le_add_right _ 10))
      (Nat.le_add_right _ _)
  | .base (.jmp _) => Nat.zero_le _
  | .rdx k i e z w => by
    show i <= 12 * k + 10 + (12 * i + 10 + costF [e, z, w])
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left i (Nat.succ_pos 11)) (Nat.le_add_right _ 10))
      (Nat.le_add_right _ _)) (Nat.le_add_left _ (12 * k + 10))

theorem cRE_mono (S0 e d d' : Nat) (h : d <= d') : cRE S0 e d <= cRE S0 e d' := by
  have a : 7 * d + 2 + (5 * (e + d) + 3) <= 7 * d' + 2 + (5 * (e + d') + 3) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 h) 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.add_le_add_left h e)) 3)
  exact Nat.add_le_add a (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add_left a S0) 1))

/-- The bound on the rest cost at any split, for t <= K. -/
def cRestB (S0 n K : Nat) : Nat := S0 + 7 * n + n + 34 + 9 + n + (cRE S0 S0 K + 5)

theorem cRest_le (P p1 p2 : List IIns) (ins : IIns) (hP : P = p1 ++ ins :: p2) (S0 t K : Nat) (ht : t <= K) :
    cRest S0 p1 ins t <= cRestB S0 (P.length + costP P) K := by
  obtain ⟨h1, h2, h3⟩ := Found.Pnp1072.place_le P p1 p2 ins hP
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 h1) S0) h2) 34) 9) h3)
    (Nat.add_le_add_right (cRE_mono S0 S0 t K ht) 5)

/-- The bound on one term of cbOf. -/
def tB (S0 w n K : Nat) : Nat := 20 * n + 15 * w + 28 + cRestB S0 n K + 15 * (S0 + w + 1 + cRestB S0 n K + 1)

theorem term_le (P p1 p2 : List IIns) (ins : IIns) (hP : P = p1 ++ ins :: p2) (S0 w t K : Nat) (ht : t <= K) :
    cCoreP S0 w p1.length p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= tB S0 w (P.length + costP P) K := by
  have r := cRest_le P p1 p2 ins hP S0 t K ht
  have l := (Found.Pnp1072.place_le P p1 p2 ins hP).1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 20 l) _) 28) r)
    (Nat.mul_le_mul_left 15 (Nat.add_le_add_right (Nat.add_le_add_left r _) 1))

theorem S0of_le (P : List IIns) : S0of P <= P.length * (P.length + costP P) :=
  sumS_le _ _ P [] (fun p1 i p2 e => Nat.le_trans (eF_le i) ((Found.Pnp1072.place_le P p1 p2 i e).2.2))

theorem cbOf_le (P : List IIns) (w K S0 : Nat) : cbOf P w K S0 <= K * (P.length * tB S0 w (P.length + costP P) K) :=
  sumK_le (fun t => sumS (fun p1 ins => cCoreP S0 w p1.length p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1)) [] P)
    _ K (fun t ht => sumS_le (fun p1 ins => cCoreP S0 w p1.length p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1))
      _ P [] (fun p1 i p2 e => term_le P p1 p2 i e S0 w t K (Nat.le_of_lt ht)))

end Found.Pnp1171

#print axioms Found.Pnp1171.mulS
#print axioms Found.Pnp1171.sumS_le
#print axioms Found.Pnp1171.sumK_le
#print axioms Found.Pnp1171.eF_le
#print axioms Found.Pnp1171.cRE_mono
#print axioms Found.Pnp1171.cRest_le
#print axioms Found.Pnp1171.term_le
#print axioms Found.Pnp1171.S0of_le
#print axioms Found.Pnp1171.cbOf_le
