/-
  T330 piece 2191. found/Pnp2191 -- counting the true bits of a computed bit function over a range is
  computed (4th cell, hNo step H8: the agreement count agrH of the advice-bit checker sums one bit per
  place j < L).

  sumB h ctx j L adds lead (h (enc (tr j) ctx)) for the places j, j+1, ..., j+L-1. The step gS on states
  enc (tr j) (enc (tr c) ctx) moves to the next place and adds the bit (gS_val); L steps give the sum
  (iterS). When h returns at most one bit, every state stays bounded (inv_S), so the sum is computed
  (cf_sumB).
    * sumB, gS, rdS, gS_val, iterS, lead_le, inv_S, cf_gS, cf_sumB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2190
import lib.Semi

namespace Found.Pnp2191

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Owf308 (lead cf_lead)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)

def sumB (h : List Bool -> List Bool) (ctx : List Bool) : Nat -> Nat -> Nat
  | _, 0 => 0
  | j, L + 1 => lead (h (enc (tr j) ctx)) + sumB h ctx (j + 1) L

def gS (h : List Bool -> List Bool) (s : List Bool) : List Bool :=
  enc (fldT 0 s ++ [true]) (enc (fldT 1 s ++ tr (lead (h (enc (fldT 0 s) (sEkT 2 s))))) (sEkT 2 s))

theorem rdS (j c : Nat) (ctx : List Bool) : fldT 0 (enc (tr j) (enc (tr c) ctx)) = tr j /\
    fldT 1 (enc (tr j) (enc (tr c) ctx)) = tr c /\ sEkT 2 (enc (tr j) (enc (tr c) ctx)) = ctx := by
  refine And.intro (fldT_enc0 _ _) (And.intro ?_ ?_)
  · rw [fldT_encS, fldT_enc0]
  · rw [sEkT_encS, sEkT_encS]
    rfl

theorem gS_val (h : List Bool -> List Bool) (j c : Nat) (ctx : List Bool) :
    gS h (enc (tr j) (enc (tr c) ctx)) = enc (tr (j + 1)) (enc (tr (c + lead (h (enc (tr j) ctx)))) ctx) := by
  have ⟨r0, r1, r2⟩ := rdS j c ctx
  unfold gS
  rw [r0, r1, r2, Found.Pnp2189.tr_snoc, Found.Pnp258.tr_add]

theorem iterS (h : List Bool -> List Bool) (ctx : List Bool) : forall (L j c : Nat),
    iterL (gS h) L (enc (tr j) (enc (tr c) ctx)) = enc (tr (j + L)) (enc (tr (c + sumB h ctx j L)) ctx)
  | 0, _, _ => rfl
  | L + 1, j, c => by
    show iterL (gS h) L (gS h (enc (tr j) (enc (tr c) ctx))) = _
    rw [gS_val, iterS h ctx L (j + 1) (c + lead (h (enc (tr j) ctx)))]
    have e1 : j + 1 + L = j + (L + 1) := by lib_nat
    have e2 : c + lead (h (enc (tr j) ctx)) + sumB h ctx (j + 1) L = c + sumB h ctx j (L + 1) := by
      show _ = c + (lead (h (enc (tr j) ctx)) + sumB h ctx (j + 1) L)
      lib_nat
    rw [e1, e2]

theorem lead_le : forall l : List Bool, lead l <= l.length
  | [] => Nat.le_refl _
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le l)

theorem sum_le (h : List Bool -> List Bool) (hh : forall y, (h y).length <= 1) (ctx : List Bool) :
    forall (L j : Nat), sumB h ctx j L <= L
  | 0, _ => Nat.le_refl _
  | L + 1, j => by
    show lead (h (enc (tr j) ctx)) + sumB h ctx (j + 1) L <= L + 1
    rw [Nat.add_comm]
    exact Nat.add_le_add (sum_le h hh ctx L (j + 1)) (Nat.le_trans (lead_le _) (hh _))

theorem cf_gS (h : List Bool -> List Bool) (ch : CompF (fun _ => True) h) : CompF (fun _ => True) (gS h) := by
  have c0 := cf_fldT 0
  have c1 := cf_fldT 1
  have c2 := cf_sEkT 2
  have cH : CompF (fun _ => True) (fun s => h (enc (fldT 0 s) (sEkT 2 s))) :=
    cf_comp _ (fun _ => True) _ h (Found.Owf274.cf_cons2 _ _ _ c0 c2) ch (fun _ _ => True.intro)
  have cL : CompF (fun _ => True) (fun s => tr (lead (h (enc (fldT 0 s) (sEkT 2 s))))) :=
    cf_comp _ (fun _ => True) _ (fun w => tr (lead w)) cH (cf_lead _) (fun _ _ => True.intro)
  exact Found.Owf274.cf_cons2 _ _ _ (Found.Owf274.cf_app2 _ _ _ c0 (Found.Owf274.cf_one _))
    (Found.Owf274.cf_cons2 _ _ _ (Found.Owf274.cf_app2 _ _ _ c1 cL) c2)

theorem cf_sumB (R : List Bool -> Prop) (h : List Bool -> List Bool) (ch : CompF (fun _ => True) h)
    (hh : forall y, (h y).length <= 1) (ctx : List Bool -> List Bool) (Lf : List Bool -> Nat)
    (cc : CompF R ctx) (cL : CompF R (fun z => tr (Lf z))) (P : PE)
    (hb : forall z, R z -> Lf z + (ctx z).length <= pe P z.length) :
    CompF R (fun z => tr (sumB h (ctx z) 0 (Lf z))) := by
  have cX : CompF R (fun z => enc (tr 0) (enc (tr 0) (ctx z))) :=
    Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil R) (Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil R) cc)
  have cI := Found.Owf229.cf_iterG R (fun _ => True) (gS h) (fun z => enc (tr 0) (enc (tr 0) (ctx z)))
    (fun z => tr (Lf z)) Lf (cf_gS h ch) cX cL (fun _ _ => rfl) (.add (.mul (.c 4) P) (.c 4)) (fun z hz i hi => by
      refine And.intro True.intro ?_
      rw [iterS, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Nat.zero_add,
        Nat.zero_add]
      have hs : sumB h (ctx z) 0 i <= Lf z := Nat.le_trans (sum_le h hh (ctx z) i 0) (Nat.le_of_lt hi)
      have hi' : i <= Lf z := Nat.le_of_lt hi
      have hP := hb z hz
      have s1 : i + i + 2 + (sumB h (ctx z) 0 i + sumB h (ctx z) 0 i + 2 + (ctx z).length) <=
          Lf z + Lf z + 2 + (Lf z + Lf z + 2 + (ctx z).length) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hi' hi') 2)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hs hs) 2) _)
      have e : Lf z + Lf z + 2 + (Lf z + Lf z + 2 + (ctx z).length) + 3 * (ctx z).length =
          4 * (Lf z + (ctx z).length) + 4 := by lib_nat
      have s2 : Lf z + Lf z + 2 + (Lf z + Lf z + 2 + (ctx z).length) <= 4 * (Lf z + (ctx z).length) + 4 := by
        rw [<- e]
        exact Nat.le_add_right _ _
      exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hP) 4)))
  have cF := cf_comp R (fun _ => True) _ (fldT 1) cI (cf_fldT 1) (fun _ _ => True.intro)
  exact cf_ext R _ _ cF (fun z _ => by rw [iterS, fldT_encS, fldT_enc0, Nat.zero_add])

end Found.Pnp2191

#print axioms Found.Pnp2191.sumB
#print axioms Found.Pnp2191.gS
#print axioms Found.Pnp2191.rdS
#print axioms Found.Pnp2191.gS_val
#print axioms Found.Pnp2191.iterS
#print axioms Found.Pnp2191.lead_le
#print axioms Found.Pnp2191.sum_le
#print axioms Found.Pnp2191.cf_gS
#print axioms Found.Pnp2191.cf_sumB
