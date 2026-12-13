/-
  T330 piece 1215. found/Pnp1215 -- the record check moves between nf and nf0 (route (a)-2, PNP_MAP
  note 91 progress 21, step (v-3), fix A: when the header field c is at least K, the condition UC for
  nf w K a c P' gives UC for nf0 P' with the same record (uc_to0); for a closed body (every next pc of
  nf0 below |P'| + 2 stays below it, Closed) every record pc of a UC record of nf0 is below |P'| + 2
  (log_in), and UC for nf0 gives UC for nf (uc_of0)).

  Closed; beq_lt, len_nf0, log_in, uc_to0, uc_of0.
    * Closed; beq_lt, len_nf0, log_in, uc_to0, uc_of0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1214
import found.Pnp1008

namespace Found.Pnp1215

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp957 (decL)
open Found.Pnp961 (InP)
open Found.Pnp969 (TrAll valid_iff)
open Found.Pnp1000 (efP)
open Found.Pnp1008 (UC)
open Found.Pnp1193 (nf)
open Found.Pnp1213 (nf0)
open Found.Pnp1214 (some_lt inP_iff next_nf erel_nf)

/-- Every next pc of nf0 below |P'| + 2 stays below it. -/
def Closed (P' : List IIns) : Prop :=
  forall pc o, pc < P'.length + 2 -> nextPc pc o (inthI (nf0 P') pc) < P'.length + 2

theorem beq_lt (a b : Nat) (h : b < a) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true =>
    have q : a = b := Nat.eq_of_beq_eq_true e
    rw [q] at h
    exact absurd h (Nat.lt_irrefl b)

theorem len_nf0 (P' : List IIns) : (nf0 P').length = P'.length + 2 + 1 := by
  show (P' ++ [IIns.base (.jmp 5)]).length + 1 + 1 = _
  rw [Found.Pnp1213.len_app1]


theorem log_in (lg : Nat -> Ev) (P' : List IIns) (T : Nat) (hC : Closed P') (h0 : (lg 0).pc = 0)
    (htr : TrAll lg (nf0 P') T) : forall u, u <= T -> (lg u).pc < P'.length + 2
  | 0, _ => by rw [h0]; exact Nat.zero_lt_succ _
  | u + 1, h => by
    rw [htr u h]
    exact hC _ _ (log_in lg P' T hC h0 htr u (Nat.le_of_succ_le h))

section
variable (xs xsim : List (List Bool)) (w T' K a c : Nat) (P' : List IIns) (s : List Bool)

theorem uc_to0 (hcK : K <= c) (h : UC xs xsim 3 w T' 2 K (nf w K a c P') s) : UC xs xsim 3 w T' 2 K (nf0 P') s := by
  obtain ⟨⟨⟨⟨hF, hI⟩, hL⟩, ⟨h0, hV⟩⟩, hR⟩ := h
  have pin : forall t, t < T' + 1 -> (decL w s t).pc < P'.length + 2 := fun t ht => by
    obtain ⟨⟨i, hi⟩, _⟩ := (inP_iff _ _ w t).1 (hI t ht)
    exact Found.Pnp817.inth_lt _ _ i hi
  have hI0 : forall t, t < T' + 1 -> InP (decL w s) (nf0 P') w t := fun t ht => by
    obtain ⟨_, hw⟩ := (inP_iff _ _ w t).1 (hI t ht)
    exact (inP_iff _ _ w t).2 ⟨some_lt _ _ (by rw [len_nf0]; exact Nat.lt_succ_of_lt (pin t ht)), hw⟩
  have tr := ((valid_iff _ _ w T').1 hV).2
  refine ⟨⟨⟨⟨hF, hI0⟩, hL⟩, ⟨h0, (valid_iff _ _ w T').2 ⟨hI0, fun t ht => ?_⟩⟩⟩, fun r hr => ?_⟩
  · rw [tr t ht]
    exact next_nf w K a c P' _ _ (pin t (Nat.lt_succ_of_lt ht))
  · have hR' := hR r hr
    rw [Found.Pnp1212.passE_rel xsim (fun _ => []) (decL w s) (efP (nf w K a c P') (decL w s)) _ r (T' + 1)
      (fun t ht => erel_nf w K a c P' _ r (beq_lt K r hr) (beq_lt c r (Nat.lt_of_lt_of_le hr hcK)) (pin t ht))] at hR'
    exact hR'

theorem uc_of0 (hcK : K <= c) (hC : Closed P') (h : UC xs xsim 3 w T' 2 K (nf0 P') s) :
    UC xs xsim 3 w T' 2 K (nf w K a c P') s := by
  obtain ⟨⟨⟨⟨hF, hI⟩, hL⟩, ⟨h0, hV⟩⟩, hR⟩ := h
  have tr := ((valid_iff _ _ w T').1 hV).2
  have pin : forall t, t < T' + 1 -> (decL w s t).pc < P'.length + 2 :=
    fun t ht => log_in (decL w s) P' T' hC h0 tr t (Nat.le_of_lt_succ ht)
  have hIn : forall t, t < T' + 1 -> InP (decL w s) (nf w K a c P') w t := fun t ht => by
    obtain ⟨_, hw⟩ := (inP_iff _ _ w t).1 (hI t ht)
    exact (inP_iff _ _ w t).2 ⟨some_lt _ _ (pin t ht), hw⟩
  refine ⟨⟨⟨⟨hF, hIn⟩, hL⟩, ⟨h0, (valid_iff _ _ w T').2 ⟨hIn, fun t ht => ?_⟩⟩⟩, fun r hr => ?_⟩
  · rw [tr t ht]
    exact (next_nf w K a c P' _ _ (pin t (Nat.lt_succ_of_lt ht))).symm
  · rw [Found.Pnp1212.passE_rel xsim (fun _ => []) (decL w s) (efP (nf w K a c P') (decL w s)) _ r (T' + 1)
      (fun t ht => erel_nf w K a c P' _ r (beq_lt K r hr) (beq_lt c r (Nat.lt_of_lt_of_le hr hcK)) (pin t ht))]
    exact hR r hr

end

end Found.Pnp1215

#print axioms Found.Pnp1215.beq_lt
#print axioms Found.Pnp1215.len_nf0
#print axioms Found.Pnp1215.log_in
#print axioms Found.Pnp1215.uc_to0
#print axioms Found.Pnp1215.uc_of0
