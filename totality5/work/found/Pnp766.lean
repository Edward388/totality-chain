/-
  T330 piece 766. found/Pnp766 -- the length of a circuit description (route (a)-3: turning the
  description count Pnp763 into a count by gates and wires).

  A formula whose variables (inputs and wires) are all below W is written with at most
  sizeF f * (W + 3) bits (len_encFa_le). A circuit of s gates, each of size at most q with
  variables below W, has a description with output wire o of length at most
  o + 1 + s (1 + q (W + 3)) + 1 (len_encD_le). Hence, by Pnp763.circ_shannon, if that number is
  at most L and pow2 (L + 1) <= pow2 (pow2 n), some truth table on n inputs is computed by no such
  circuit (circ_shannon_sz).
    * VarsB, GatesB; ar1, ar2, len_unA_le, len_encFa_le, len_encCa_le, len_encD_le, circ_shannon_sz.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp763

namespace Found.Pnp766

open Found.Pnp9 (pow2)
open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ)
open Found.Pnp760 (unA encFa encCa encD sizeF tabC)
open Found.Pnp763 (circ_shannon)

/-- All variables of the formula are below W. -/
def VarsB (W : Nat) : FmV (Sum Nat Nat) -> Prop
  | .var (.inl i) => i < W
  | .var (.inr w) => w < W
  | .cst _ => True
  | .neg f => VarsB W f
  | .and f g => VarsB W f /\ VarsB W g
  | .or f g => VarsB W f /\ VarsB W g

/-- Every gate has size at most q and variables below W. -/
def GatesB (q W : Nat) : Circ -> Prop
  | [] => True
  | g :: C => (sizeF g <= q /\ VarsB W g) /\ GatesB q W C

theorem ar1 (R a b K : Nat) : R + b * K + a * K + K = R + (a + b + 1) * K := by
  rw [Nat.succ_mul, Found.Pnp98.add_mul', Nat.add_right_comm R (b * K), Nat.add_assoc R (a * K) (b * K)]
  exact Nat.add_assoc _ _ _

theorem ar2 (R l Q : Nat) : R + l * (1 + Q) + 1 + Q = R + (l + 1) * (1 + Q) := by
  rw [Nat.add_assoc (R + l * (1 + Q)) 1 Q, Nat.add_assoc R, Nat.succ_mul]

theorem len_unA_le : forall (i : Nat) (r : List Bool), (unA i r).length = r.length + i + 1
  | 0, _ => rfl
  | i + 1, r => congrArg Nat.succ (len_unA_le i r)

theorem len_encFa_le (W : Nat) : forall (f : FmV (Sum Nat Nat)) (r : List Bool), VarsB W f ->
    (encFa f r).length <= r.length + sizeF f * (W + 3)
  | .var (.inl i), r, h => by
    show (unA i r).length + 1 + 1 + 1 <= r.length + 1 * (W + 3)
    rw [len_unA_le, Nat.one_mul]
    show r.length + (i + 1) + 3 <= r.length + W + 3
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.succ_le_of_lt h) _) 3
  | .var (.inr i), r, h => by
    show (unA i r).length + 1 + 1 + 1 <= r.length + 1 * (W + 3)
    rw [len_unA_le, Nat.one_mul]
    show r.length + (i + 1) + 3 <= r.length + W + 3
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.succ_le_of_lt h) _) 3
  | .cst _, r, _ => by
    show r.length + 1 + 1 + 1 <= r.length + 1 * (W + 3)
    rw [Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_add_left 3 W) r.length
  | .neg f, r, h => by
    show (encFa f r).length + 1 + 1 + 1 <= r.length + (sizeF f + 1) * (W + 3)
    rw [Nat.succ_mul, <- Nat.add_assoc]
    show (encFa f r).length + 3 <= _
    exact Nat.add_le_add (len_encFa_le W f r h) (Nat.le_add_left 3 W)
  | .and f g, r, h => by
    have h1 := len_encFa_le W g r h.2
    have h2 := len_encFa_le W f (encFa g r) h.1
    show (encFa f (encFa g r)).length + 1 + 1 + 1 <= r.length + (sizeF f + sizeF g + 1) * (W + 3)
    refine Nat.le_trans ?_ (Nat.le_of_eq (ar1 r.length (sizeF f) (sizeF g) (W + 3)))
    show (encFa f (encFa g r)).length + 3 <= r.length + sizeF g * (W + 3) + sizeF f * (W + 3) + (W + 3)
    exact Nat.add_le_add (Nat.le_trans h2 (Nat.add_le_add_right h1 _)) (Nat.le_add_left 3 W)
  | .or f g, r, h => by
    have h1 := len_encFa_le W g r h.2
    have h2 := len_encFa_le W f (encFa g r) h.1
    show (encFa f (encFa g r)).length + 1 + 1 + 1 <= r.length + (sizeF f + sizeF g + 1) * (W + 3)
    refine Nat.le_trans ?_ (Nat.le_of_eq (ar1 r.length (sizeF f) (sizeF g) (W + 3)))
    show (encFa f (encFa g r)).length + 3 <= r.length + sizeF g * (W + 3) + sizeF f * (W + 3) + (W + 3)
    exact Nat.add_le_add (Nat.le_trans h2 (Nat.add_le_add_right h1 _)) (Nat.le_add_left 3 W)

theorem len_encCa_le (q W : Nat) : forall (C : Circ) (r : List Bool), GatesB q W C ->
    (encCa C r).length <= r.length + C.length * (1 + q * (W + 3)) + 1
  | [], r, _ => by
    show r.length + 1 <= r.length + 0 * (1 + q * (W + 3)) + 1
    rw [Nat.zero_mul]
    exact Nat.le_refl _
  | g :: C, r, h => by
    have h1 := len_encCa_le q W C r h.2
    have h2 := len_encFa_le W g (encCa C r) h.1.2
    have h3 : sizeF g * (W + 3) <= q * (W + 3) := Nat.mul_le_mul_right _ h.1.1
    show (encFa g (encCa C r)).length + 1 <= r.length + (C.length + 1) * (1 + q * (W + 3)) + 1
    exact Nat.succ_le_succ (Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add h1 h3)
      (Nat.le_of_eq (ar2 r.length C.length (q * (W + 3))))))

theorem len_encD_le (q W : Nat) (C : Circ) (o : Nat) (h : GatesB q W C) :
    (encD C o).length <= o + 1 + C.length * (1 + q * (W + 3)) + 1 := by
  show (unA o (encCa C [])).length <= _
  rw [len_unA_le]
  have hc := len_encCa_le q W C [] h
  rw [show ([] : List Bool).length = 0 from rfl, Nat.zero_add] at hc
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hc o) 1)
    (Nat.le_of_eq (congrArg Nat.succ ((Nat.add_comm _ o).trans (Nat.add_right_comm o 1 _).symm)))

/-- Some truth table on n inputs is computed by no circuit of s gates, each of size at most q,
    with variables below W and output wire o, when the description bound fits. -/
theorem circ_shannon_sz (n L q W s o : Nat) (h : pow2 (L + 1) <= pow2 (pow2 n))
    (hL : o + 1 + s * (1 + q * (W + 3)) + 1 <= L) :
    Exists fun p : List Bool => p.length = pow2 n /\
      forall C : Circ, C.length = s -> GatesB q W C -> Not (tabC n C o = p) := by
  have ⟨p, hp, hc⟩ := circ_shannon n L h
  refine ⟨p, hp, fun C hs hg => hc C o (Nat.le_trans (len_encD_le q W C o hg) ?_)⟩
  rw [hs]
  exact hL

end Found.Pnp766

#print axioms Found.Pnp766.ar1
#print axioms Found.Pnp766.ar2
#print axioms Found.Pnp766.len_unA_le
#print axioms Found.Pnp766.len_encFa_le
#print axioms Found.Pnp766.len_encCa_le
#print axioms Found.Pnp766.len_encD_le
#print axioms Found.Pnp766.circ_shannon_sz
