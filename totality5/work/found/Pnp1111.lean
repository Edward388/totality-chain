/-
  T330 piece 1111. found/Pnp1111 -- intersection and union with an NP_RM language stay at every
  level from the first on (route (a)-3: for L1 in SigK 1 with P_RM verifier V1 and L2 in SigK (j+1),
  L1 and L2 is the bounded existential quantifier of t |-> !(V1 t) && L2 (fET t), which is in
  SigK (j+1) by Pnp1105 (reduction by fET, intersection with a P test) and merges by Pnp1099; for
  the union the inner language is !(V1 t) || L2 (fET t), and the empty string is a witness of
  length 0 when L2 holds).

  bf_inP: a P_RM language is a test of Pnp1010. ex_or: moving a constant disjunct out of a bounded
  existential quantifier. np_and, np_or.
    * bf_inP, ex_or, np_and, np_or.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1105
import found.Pnp1099
import found.Pnp1062

namespace Found.Pnp1111

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp914 (SigK)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Owf4 (InPrm)

theorem bf_inP (V : List Bool -> Bool) (h : InPrm V) : BF T V :=
  match h with
  | ⟨D, e, hD⟩ => Found.Pnp1062.bf_dec V D e hD (fun x => x) (Found.Owf219.cf_id _)

theorem or_t (a b : Bool) (h : (a || b) = true) : a = true \/ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem ex_or (B : Nat) (P : List Bool -> Bool) (q : Bool) :
    (Exists fun y : List Bool => y.length <= B /\ (P y || q) = true) <->
      ((Exists fun y : List Bool => y.length <= B /\ P y = true) \/ q = true) :=
  Iff.intro
    (fun ⟨y, hy, h⟩ => match or_t _ _ h with
      | Or.inl hp => Or.inl ⟨y, hy, hp⟩
      | Or.inr hq => Or.inr hq)
    (fun h => match h with
      | Or.inl ⟨y, hy, hp⟩ => ⟨y, hy, by rw [hp]; rfl⟩
      | Or.inr hq => ⟨[], Nat.zero_le B, by rw [hq]; cases P [] <;> rfl⟩)

theorem and_t (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem np_and (j : Nat) (L1 L2 : List Bool -> Bool) (h1 : SigK 1 L1) (h2 : SigK (j + 1) L2) :
    SigK (j + 1) (fun x => L1 x && L2 x) :=
  match h1 with
  | ⟨V1, b, hV1, hL1⟩ =>
    Found.Pnp1099.sig_proj j (fun t => L2 (fET t) && !(V1 t))
      (Found.Pnp1105.sig_andP (j + 1) _ (Found.Pnp1105.sig_red (j + 1) L2 h2 fET .x cf_fET Found.Pnp1013.fET_le)
        _ (Found.Pnp1010.bf_not T _ (bf_inP V1 hV1)))
      b _ (fun x => Iff.intro
        (fun h => match and_t _ _ h with
          | ⟨a1, a2⟩ => match (hL1 x).1 a1 with
            | ⟨y, hy, hv⟩ => ⟨y, hy, (by
                show (L2 (fET (enc x y)) && !(V1 (enc x y))) = true
                rw [fET_enc, a2, hv]
                rfl)⟩)
        (fun ⟨y, hy, hv⟩ => by
          have hv' : (L2 (fET (enc x y)) && !(V1 (enc x y))) = true := hv
          rw [fET_enc] at hv'
          obtain ⟨a2, a1⟩ := and_t _ _ hv'
          show (L1 x && L2 x) = true
          rw [(hL1 x).2 ⟨y, hy, a1⟩, a2]
          rfl))

theorem np_or (j : Nat) (L1 L2 : List Bool -> Bool) (h1 : SigK 1 L1) (h2 : SigK (j + 1) L2) :
    SigK (j + 1) (fun x => L1 x || L2 x) :=
  match h1 with
  | ⟨V1, b, hV1, hL1⟩ =>
    Found.Pnp1099.sig_proj j (fun t => (!(V1 t)) || L2 (fET t))
      (Found.Pnp1105.sig_orP (j + 1) _ (Found.Pnp1105.sig_red (j + 1) L2 h2 fET .x cf_fET Found.Pnp1013.fET_le)
        _ (Found.Pnp1010.bf_not T _ (bf_inP V1 hV1)))
      b _ (fun x => by
        refine Iff.trans ?_ (Iff.trans (ex_or (pe b x.length) (fun y => !(V1 (enc x y))) (L2 x)).symm
          (Iff.intro (fun ⟨y, hy, h⟩ => ⟨y, hy, (by
              show ((!(V1 (enc x y))) || L2 (fET (enc x y))) = true
              rw [fET_enc]
              exact h)⟩)
            (fun ⟨y, hy, h⟩ => ⟨y, hy, (by
              have h' : ((!(V1 (enc x y))) || L2 (fET (enc x y))) = true := h
              rw [fET_enc] at h'
              exact h')⟩)))
        refine Iff.intro (fun h => ?_) (fun h => ?_)
        · cases or_t _ _ h with
          | inl a => exact Or.inl ((hL1 x).1 a)
          | inr a => exact Or.inr a
        · show (L1 x || L2 x) = true
          cases h with
          | inl a => rw [(hL1 x).2 a]; rfl
          | inr a => rw [a]; cases L1 x <;> rfl)

end Found.Pnp1111

#print axioms Found.Pnp1111.bf_inP
#print axioms Found.Pnp1111.or_t
#print axioms Found.Pnp1111.ex_or
#print axioms Found.Pnp1111.and_t
#print axioms Found.Pnp1111.np_and
#print axioms Found.Pnp1111.np_or
