/-
  T330 piece 1029. found/Pnp1029 -- the ceiling logarithm in unary (route (a)-3, choosing the
  parameter m of Kannan's language: m n must satisfy Lf n + 1 <= pow2 (m n) with pow2 (m n)
  polynomial; the least j with v <= pow2 j is computed by a loop that doubles a unary counter
  while it is below v).

  stC j v = enc (tr j) (enc (tr (pow2 j)) (enc (tr v) [])); gC advances j when pow2 j < v. clS:
  the value after i steps. clS_le, clS_up: after v steps, v <= pow2 j and pow2 j <= v + v + 1. cf_clg:
  tr (clS (V z) (V z)) is computed when tr (V z) is computed and V z is polynomially bounded (8 V z + 8 <= pe B |z|).
    * stC, gC, advC, nxC, clS; gC_step, iter_clS, clS_inv, clS_le, clS_up, cf_gC, e9, e10, cf_clg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1026
import found.Pnp310

namespace Found.Pnp1029

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_third cf_snd)
open Found.Pnp241 (selE sel_le sel_gt)

def stC (j v : Nat) : List Bool := enc (tr j) (enc (tr (pow2 j)) (enc (tr v) []))

def advC (z : List Bool) : List Bool :=
  enc (fE z ++ [true]) (enc (fE (sE z) ++ fE (sE z)) (enc (fE (sE (sE z))) []))

def gC (z : List Bool) : List Bool := selE z (advC z) (fE (sE (sE z))).length (fE (sE z)).length

def nxC (v j : Nat) : Nat := match Nat.ble v (pow2 j) with
  | true => j
  | false => j + 1

def clS (v : Nat) : Nat -> Nat
  | 0 => 0
  | i + 1 => nxC v (clS v i)

theorem gC_step (j v : Nat) : gC (stC j v) = stC (nxC v j) v := by
  unfold gC
  have e1 : fE (sE (sE (stC j v))) = tr v := by unfold stC; rw [sE_enc, sE_enc, fE_enc]
  have e2 : fE (sE (stC j v)) = tr (pow2 j) := by unfold stC; rw [sE_enc, fE_enc]
  rw [e1, e2, Found.Owf147.tr_len, Found.Owf147.tr_len]
  unfold nxC
  cases h : Nat.ble v (pow2 j) with
  | true => exact sel_le _ _ v (pow2 j) (Nat.le_of_ble_eq_true h)
  | false =>
    have hl : pow2 j < v := Nat.gt_of_not_le (fun hh => by rw [Nat.ble_eq_true_of_le hh] at h; cases h)
    rw [sel_gt _ _ v (pow2 j) hl]
    unfold advC stC
    rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]
    show enc (tr j ++ tr 1) (enc (tr (pow2 j) ++ tr (pow2 j)) (enc (tr v) [])) = _
    rw [Found.Owf195.tr_app, Found.Owf195.tr_app]
    rfl

theorem iter_clS (v : Nat) : forall i, iterL gC i (stC 0 v) = stC (clS v i) v
  | 0 => rfl
  | i + 1 => by
    rw [Found.Pnp995.iter_succ', iter_clS v i, gC_step]
    rfl

/-- The invariant: j steps were taken only while below v, and after i steps j = i or v <= pow2 j. -/
theorem clS_inv (v : Nat) : forall i, (clS v i = 0 \/ Exists fun j' => clS v i = j' + 1 /\ pow2 j' < v) /\
    (clS v i = i \/ v <= pow2 (clS v i)) /\ clS v i <= i
  | 0 => ⟨Or.inl rfl, Or.inl rfl, Nat.le_refl 0⟩
  | i + 1 => by
    obtain ⟨a, b, c⟩ := clS_inv v i
    cases h : Nat.ble v (pow2 (clS v i)) with
    | true =>
      have e : clS v (i + 1) = clS v i := by show nxC v (clS v i) = _; unfold nxC; rw [h]
      rw [e]
      exact ⟨a, Or.inr (Nat.le_of_ble_eq_true h), Nat.le_succ_of_le c⟩
    | false =>
      have e : clS v (i + 1) = clS v i + 1 := by show nxC v (clS v i) = _; unfold nxC; rw [h]
      have hl : pow2 (clS v i) < v := Nat.gt_of_not_le (fun hh => by rw [Nat.ble_eq_true_of_le hh] at h; cases h)
      rw [e]
      refine ⟨Or.inr ⟨_, rfl, hl⟩, ?_, Nat.succ_le_succ c⟩
      cases b with
      | inl e' => exact Or.inl (by rw [e'])
      | inr hv => exact absurd hv (Nat.not_le_of_gt hl)

theorem clS_le (v : Nat) : v <= pow2 (clS v v) := by
  cases (clS_inv v v).2.1 with
  | inl e => rw [e]; exact Nat.le_of_lt (Found.Pnp310.lt_pow2 v)
  | inr h => exact h

theorem clS_up (v : Nat) : pow2 (clS v v) <= v + v + 1 := by
  cases (clS_inv v v).1 with
  | inl e => rw [e]; exact Nat.le_add_left 1 _
  | inr h =>
    obtain ⟨j', e, hl⟩ := h
    rw [e]
    show pow2 j' + pow2 j' <= v + v + 1
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hl) (Nat.le_of_lt hl)) (Nat.le_add_right _ 1)

theorem cf_gC : CompF IsE3 gC := by
  have cF : CompF IsE3 fE := cf_mono IsE IsE3 fE cf_fst (fun z h => by obtain ⟨a, b, c, r, e⟩ := h; exact ⟨a, _, e⟩)
  have cS : CompF IsE3 (fun z => fE (sE z)) := cf_mono IsE2 IsE3 _ cf_snd
    (fun z h => by obtain ⟨a, b, c, r, e⟩ := h; exact ⟨a, b, _, e⟩)
  have cT : CompF IsE3 (fun z => fE (sE (sE z))) := cf_third
  have cA : CompF IsE3 advC :=
    Found.Owf274.cf_cons2 IsE3 _ _ (Found.Owf274.cf_app2 IsE3 _ _ cF (Found.Owf274.cf_one IsE3))
      (Found.Owf274.cf_cons2 IsE3 _ _ (Found.Owf274.cf_app2 IsE3 _ _ cS cS)
        (Found.Owf274.cf_cons2 IsE3 _ _ cT (Found.Owf222.cf_nil _)))
  exact Found.Pnp1010.cf_sel IsE3 _ _ (fun z => (fE (sE (sE z))).length) (fun z => (fE (sE z)).length)
    (Found.Owf219.cf_id IsE3) cA (Found.Pnp1023.cf_lenOf IsE3 _ cT) (Found.Pnp1023.cf_lenOf IsE3 _ cS)

theorem e9 (a b c : Nat) : a + a + 2 + (b + b + 2 + (c + c + 2 + 0)) = a + a + b + b + c + c + 6 := by lib_nat

theorem e10 (v : Nat) : v + v + (v + v + 1) + (v + v + 1) + v + v + 6 = 8 * v + 8 := by lib_nat

theorem cf_clg (R : List Bool -> Prop) (V : List Bool -> Nat) (cV : CompF R (fun z => tr (V z))) (B : PE)
    (hb : forall z, R z -> 8 * V z + 8 <= pe B z.length) : CompF R (fun z => tr (clS (V z) (V z))) := by
  have c0 : CompF R (fun z => stC 0 (V z)) :=
    Found.Owf274.cf_cons2 R _ _ (Found.Owf222.cf_nil R)
      (Found.Owf274.cf_cons2 R _ _ (Found.Owf274.cf_one R) (Found.Owf274.cf_cons2 R _ _ cV (Found.Owf222.cf_nil R)))
  have cI := Found.Owf229.cf_iterG R IsE3 gC (fun z => stC 0 (V z)) (fun z => tr (V z)) V cf_gC c0 cV
    (fun _ _ => rfl) B (fun z hz i hi => by
      rw [iter_clS]
      refine ⟨⟨_, _, _, _, rfl⟩, ?_⟩
      have hj : clS (V z) i <= V z := Nat.le_trans (clS_inv (V z) i).2.2 (Nat.le_of_lt hi)
      have hp : pow2 (clS (V z) i) <= V z + V z + 1 := by
        cases (clS_inv (V z) i).1 with
        | inl e => rw [e]; exact Nat.le_add_left 1 _
        | inr h =>
          obtain ⟨j', e, hl⟩ := h
          rw [e]
          exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hl) (Nat.le_of_lt hl)) (Nat.le_add_right _ 1)
      refine Nat.le_trans ?_ (hb z hz)
      unfold stC
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len,
        Found.Owf147.tr_len, List.length_nil, e9]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hj hj) hp) hp) (V z)) (V z)) 6) (Nat.le_of_eq (e10 (V z))))
  refine cf_ext R _ _ (cf_comp R IsE _ fE cI cf_fst (fun z _ => ?_)) (fun z _ => ?_)
  · rw [iter_clS]; exact ⟨_, _, rfl⟩
  · show tr (clS (V z) (V z)) = fE (iterL gC (V z) (stC 0 (V z)))
    rw [iter_clS]
    unfold stC
    rw [fE_enc]

end Found.Pnp1029

#print axioms Found.Pnp1029.gC_step
#print axioms Found.Pnp1029.iter_clS
#print axioms Found.Pnp1029.clS_inv
#print axioms Found.Pnp1029.clS_le
#print axioms Found.Pnp1029.clS_up
#print axioms Found.Pnp1029.cf_gC
#print axioms Found.Pnp1029.e9
#print axioms Found.Pnp1029.e10
#print axioms Found.Pnp1029.cf_clg
