/-
  T330 piece 2181. found/Pnp2181 -- reading the rest of a pair is computed on every string (4th cell, hNo
  step H1: the input of the advice-bit language is a chain of pairs enc f1 (enc f2 ...)).

  Pnp261 computes the first part fET of Owf219.unE on every string by iterating gS. The same iteration
  leaves the rest after the separator: dropping its first two bits gives the second part of unE
  (snd_iter, sET_val, sET_enc), and that is computed on every string (cf_sET). sEkT k drops k pairs and
  fldT k reads the k-th field; both are computed on every string (cf_sEkT, cf_fldT).
    * snd_iter, sET, sET_val, sET_enc, cf_sET, sEkT, cf_sEkT, fldT, cf_fldT, fldT_enc0, fldT_encS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2180

namespace Found.Pnp2181

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Owf37 (dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE unE fE_enc sE_enc cf_drop cf_comp cf_ext cf_id)
open Found.Owf274 (cf_one)
open Found.Owf275 (cf_dp2)
open Found.Pnp261 (gS gS_fix gS_cont iter_fix iter_isE keyN fET fET_val fET_enc cf_fET)

theorem snd_iter : forall (z a : List Bool) (n : Nat), z.length <= n -> dp 2 (sE (iterL gS n (enc a z))) = (unE z).2
  | [], a, n, _ => by
    rw [iter_fix gS _ (gS_fix _ (Or.inl (by rw [sE_enc]; exact Nat.zero_le 1))) n, sE_enc]
    rfl
  | [false], a, n, _ => by
    rw [iter_fix gS _ (gS_fix _ (Or.inl (by rw [sE_enc]; exact Nat.le_refl 1))) n, sE_enc]
    rfl
  | [true], a, n, _ => by
    have hk : 2 < keyN (sE (enc a [true])) := by rw [sE_enc]; exact Nat.lt_succ_self 2
    rw [iter_fix gS _ (gS_fix _ (Or.inr hk)) n, sE_enc]
    rfl
  | true :: c :: r, a, n, _ => by
    have hk : 2 < keyN (sE (enc a (true :: c :: r))) := by
      rw [sE_enc]
      show 2 < Found.Owf308.lead (true :: Found.Owf37.tk 0 (c :: r)) + Found.Owf308.lead (true :: Found.Owf37.tk 0 (c :: r)) +
        (true :: c :: Found.Owf37.tk 0 r).length
      rw [Found.Pnp241.tk0, Found.Pnp241.tk0]
      exact Nat.lt_succ_of_le (Nat.le_succ 2)
    rw [iter_fix gS _ (gS_fix _ (Or.inr hk)) n, sE_enc]
    cases r <;> rfl
  | false :: c :: r, a, 0, h => absurd h (Nat.not_succ_le_zero _)
  | false :: c :: r, a, n + 1, h => by
    show dp 2 (sE (iterL gS n (gS (enc a (false :: c :: r))))) = _
    rw [gS_cont]
    have hr : r.length <= n := Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ h)
    rw [snd_iter r (a ++ [c]) n hr]
    rfl

def sET (z : List Bool) : List Bool := dp 1 (dp 1 (sE (iterL gS z.length (enc [] z))))

theorem dp11 : forall l : List Bool, dp 1 (dp 1 l) = dp 2 l
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by cases l <;> rfl

theorem sET_val (z : List Bool) : sET z = (unE z).2 := by
  unfold sET
  rw [dp11]
  exact snd_iter z [] z.length (Nat.le_refl _)

theorem sET_enc (x w : List Bool) : sET (enc x w) = w := by
  rw [sET_val]
  exact congrArg Prod.snd (Found.Owf219.unE_enc x w)

theorem cf_sET : CompF (fun _ => True) sET := by
  have cI : CompF (fun _ => True) (fun z => sE (iterL gS z.length (enc [] z))) :=
    cf_comp (fun _ => True) IsE _ sE (by
        refine Found.Owf229.cf_iterG (fun _ => True) IsE gS (fun z => enc [] z) (fun z => Found.Pnp23.tr z.length) (fun z => z.length) Found.Pnp261.cf_gS
          (Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil _) (cf_id _)) (Found.Owf222.cf_len _) (fun _ _ => rfl) (.add .x (.c 2)) ?_
        intro z _ i _
        have ⟨h1, h2⟩ := iter_isE i (enc [] z) (Exists.intro [] (Exists.intro z rfl))
        refine And.intro h1 (Nat.le_trans h2 (Nat.le_of_eq ?_))
        rw [Found.Owf140.enc_len]
        show 0 + 0 + 2 + z.length = z.length + 2
        exact Nat.add_comm _ _) cf_drop
      (fun z _ => (iter_isE z.length (enc [] z) (Exists.intro [] (Exists.intro z rfl))).1)
  have c1 := cf_dp2 (fun _ => True) (fun _ => Found.Pnp23.tr 1) _ (cf_one _) cI (fun _ => 1) (fun _ _ => rfl)
  have c2 := cf_dp2 (fun _ => True) (fun _ => Found.Pnp23.tr 1) _ (cf_one _) c1 (fun _ => 1) (fun _ _ => rfl)
  exact c2

def sEkT : Nat -> List Bool -> List Bool
  | 0, z => z
  | k + 1, z => sEkT k (sET z)

theorem cf_sEkT : forall k : Nat, CompF (fun _ => True) (sEkT k)
  | 0 => cf_id _
  | k + 1 => cf_comp (fun _ => True) (fun _ => True) sET (sEkT k) cf_sET (cf_sEkT k) (fun _ _ => True.intro)

def fldT (k : Nat) (z : List Bool) : List Bool := fET (sEkT k z)

theorem cf_fldT (k : Nat) : CompF (fun _ => True) (fldT k) :=
  cf_comp (fun _ => True) (fun _ => True) (sEkT k) fET (cf_sEkT k) cf_fET (fun _ _ => True.intro)

theorem fldT_enc0 (x w : List Bool) : fldT 0 (enc x w) = x := fET_enc x w

theorem fldT_encS (k : Nat) (x w : List Bool) : fldT (k + 1) (enc x w) = fldT k w := by
  show fET (sEkT k (sET (enc x w))) = fET (sEkT k w)
  rw [sET_enc]

theorem sEkT_encS (k : Nat) (x w : List Bool) : sEkT (k + 1) (enc x w) = sEkT k w := by
  show sEkT k (sET (enc x w)) = sEkT k w
  rw [sET_enc]

end Found.Pnp2181

#print axioms Found.Pnp2181.snd_iter
#print axioms Found.Pnp2181.sET
#print axioms Found.Pnp2181.dp11
#print axioms Found.Pnp2181.sET_val
#print axioms Found.Pnp2181.sET_enc
#print axioms Found.Pnp2181.cf_sET
#print axioms Found.Pnp2181.sEkT
#print axioms Found.Pnp2181.cf_sEkT
#print axioms Found.Pnp2181.fldT
#print axioms Found.Pnp2181.cf_fldT
#print axioms Found.Pnp2181.fldT_enc0
#print axioms Found.Pnp2181.fldT_encS
#print axioms Found.Pnp2181.sEkT_encS
