/-
  T330 piece 995. found/Pnp995 -- the list of all strings of a length as a computed list code
  (route (a)-3, toward V0c in P_RM: the table tabZ m d of Pnp989 is a map over allBits m; here the
  list code cList of allBits m is built by m doubling steps, each a computed map (Pnp661) that puts
  false, and then true, in front of every member).

  hB b w puts b in front of the second part of w. dstep z: the two maps over the list coded by z,
  appended. dstep (cList id xs) = cList id (mapC false xs ++ mapC true xs) (dstep_val), so m steps
  from the code of [[]] give the code of allBits m (allC_val). dstep is computed on list codes
  (cf_dstep).
    * hB, dstep, IsCL, Bh; cl_app, hB_enc, cl_map, dstep_val, iter_succ', allC_val, mem_len, cf_hB,
      cf_dstepB, cf_dstep, dstep_cl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp661
import found.Pnp271
import found.Pnp9

namespace Found.Pnp995

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext IsE2 fE sE fE_enc sE_enc cf_pair cf_id)
open Found.Pnp614 (cList)

def hB (b : Bool) (w : List Bool) : List Bool := b :: fE (sE w)

def dstep (z : List Bool) : List Bool :=
  Found.Pnp661.mapC (hB false) [] (enc [] (enc z [])) ++ Found.Pnp661.mapC (hB true) [] (enc [] (enc z []))

def IsCL (z : List Bool) : Prop := Exists fun xs : List (List Bool) => z = cList (fun x => x) xs

def Bh : PE := .add .x (.c 1)

theorem cl_app : forall (A B : List (List Bool)), cList (fun x => x) (A ++ B) = cList (fun x => x) A ++ cList (fun x => x) B
  | [], _ => rfl
  | a :: A, B => by
    show enc a (cList (fun x => x) (A ++ B)) = enc a (cList (fun x => x) A) ++ cList (fun x => x) B
    rw [cl_app A B]
    show Found.Pnp4.dbl a ++ (true :: true :: (cList (fun x => x) A ++ cList (fun x => x) B)) =
      (Found.Pnp4.dbl a ++ true :: true :: cList (fun x => x) A) ++ cList (fun x => x) B
    rw [Found.Owf140.app_assoc']
    rfl

theorem hB_enc (b : Bool) (c x : List Bool) : hB b (enc c (enc x [])) = b :: x := by
  show b :: fE (sE (enc c (enc x []))) = b :: x
  rw [sE_enc, fE_enc]

theorem cl_map (b : Bool) : forall xs : List (List Bool),
    cList (fun x => hB b (enc [] (enc x []))) xs = cList (fun x => x) (Found.Pnp8.mapC b xs)
  | [] => rfl
  | x :: xs => by
    show enc (hB b (enc [] (enc x []))) (cList (fun x => hB b (enc [] (enc x []))) xs) =
      enc (b :: x) (cList (fun x => x) (Found.Pnp8.mapC b xs))
    rw [hB_enc, cl_map b xs]

theorem dstep_val (xs : List (List Bool)) :
    dstep (cList (fun x => x) xs) = cList (fun x => x) (Found.Pnp8.mapC false xs ++ Found.Pnp8.mapC true xs) := by
  unfold dstep
  rw [Found.Pnp661.mapC_val, Found.Pnp661.mapC_val, cl_map, cl_map, cl_app]

theorem iter_succ' (g : List Bool -> List Bool) : forall (m : Nat) (x : List Bool), iterL g (m + 1) x = g (iterL g m x)
  | 0, _ => rfl
  | m + 1, x => iter_succ' g m (g x)

theorem allC_val : forall m : Nat, iterL dstep m (cList (fun x => x) [[]]) = cList (fun x => x) (allBits m)
  | 0 => rfl
  | m + 1 => by
    rw [iter_succ', allC_val m, dstep_val]
    rfl

theorem mem_len (x : List Bool) : forall xs : List (List Bool), x ∈ xs -> x.length <= (cList (fun x => x) xs).length
  | [], h => nomatch h
  | a :: as, h => by
    show x.length <= (enc a (cList (fun x => x) as)).length
    rw [Found.Owf140.enc_len]
    cases h with
    | head => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
    | tail _ h' => exact Nat.le_trans (mem_len x as h') (Nat.le_add_left _ _)

theorem cf_hB (b : Bool) : CompF IsE2 (hB b) :=
  cf_ext IsE2 _ _ (Found.Owf274.cf_app2 IsE2 (fun _ => [b]) (fun w => fE (sE w)) (Found.Pnp271.cf_const IsE2 [b])
    Found.Owf221.cf_snd) (fun _ _ => rfl)

theorem cf_dstepB (b : Bool) : CompF IsCL (fun z => Found.Pnp661.mapC (hB b) [] (enc [] (enc z []))) :=
  cf_comp IsCL (Found.Pnp661.RM IsE2 (fun _ => True) (hB b) Bh) (fun z => enc [] (enc z [])) (Found.Pnp661.mapC (hB b) [])
    (cf_pair IsCL (fun _ => []) (fun z => z) (Found.Owf222.cf_nil IsCL) (cf_id IsCL))
    (Found.Pnp661.cf_mapC (hB b) [] IsE2 (fun _ => True) Bh (cf_hB b) (Found.Owf222.cf_nil _) (fun c _ => ⟨c, [], [], rfl⟩))
    (fun z hz => by
      obtain ⟨xs, e⟩ := hz
      refine ⟨[], xs, by rw [e], True.intro, fun x _ => ⟨[], x, [], rfl⟩, fun x hx => ?_⟩
      rw [hB_enc]
      show x.length + 1 <= (enc [] (enc z [])).length + 1
      refine Nat.succ_le_succ (Nat.le_trans (mem_len x xs hx) ?_)
      rw [← e, Found.Owf140.enc_len, Found.Owf140.enc_len]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

theorem cf_dstep : CompF IsCL dstep :=
  cf_ext IsCL _ _ (Found.Owf274.cf_app2 IsCL _ _ (cf_dstepB false) (cf_dstepB true)) (fun _ _ => rfl)

theorem dstep_cl (z : List Bool) (h : IsCL z) : IsCL (dstep z) := by
  obtain ⟨xs, e⟩ := h
  rw [e, dstep_val]
  exact ⟨_, rfl⟩

end Found.Pnp995

#print axioms Found.Pnp995.cl_app
#print axioms Found.Pnp995.hB_enc
#print axioms Found.Pnp995.cl_map
#print axioms Found.Pnp995.dstep_val
#print axioms Found.Pnp995.iter_succ'
#print axioms Found.Pnp995.allC_val
#print axioms Found.Pnp995.mem_len
#print axioms Found.Pnp995.cf_hB
#print axioms Found.Pnp995.cf_dstepB
#print axioms Found.Pnp995.cf_dstep
#print axioms Found.Pnp995.dstep_cl
