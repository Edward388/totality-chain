/-
  T330 piece 244. found/Pnp244 -- writing a register of a coded register list is computed
  (route W, W3 step U2 (c3)).

  On enc (1^r) (enc v (encR rs)) with r < |rs|: walk r entries (Pnp243) to D = encR (dropR r rs),
  keep the prefix of encR rs of length |encR rs| - |D| (computed as dp |D| (1^|encR rs|)), and
  append enc v (sE D). The result is encR (Pnp239.updL rs r v).
    * takeR, split_R, encR_app, updL_split, sE_drop, tr_dp, tk_app;
    * WR, writeF, write_val, cf_write.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp243

namespace Found.Pnp244

open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_ext)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf275 (cf_dp2 cf_tk2)
open Found.Pnp238 (len_app' app_assoc')
open Found.Pnp239 (updL)
open Found.Pnp240 (dp0)
open Found.Pnp243 (encR dropR RR walkF walk_val ise_drop cf_walk)

def takeR : Nat -> List (List Bool) -> List (List Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, v :: rs => v :: takeR n rs

theorem split_R : forall (n : Nat) (rs : List (List Bool)), takeR n rs ++ dropR n rs = rs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, v :: rs => congrArg (v :: ·) (split_R n rs)

theorem encR_app : forall (A B : List (List Bool)), encR (A ++ B) = encR A ++ encR B
  | [], _ => rfl
  | v :: A, B => by
    show dbl v ++ (true :: true :: encR (A ++ B)) = (dbl v ++ (true :: true :: encR A)) ++ encR B
    rw [encR_app A B, app_assoc']
    rfl

theorem updL_split (v : List Bool) : forall (r : Nat) (rs : List (List Bool)), r < rs.length ->
    updL rs r v = takeR r rs ++ v :: dropR (r + 1) rs
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | r + 1, w :: rs, h => congrArg (w :: ·) (updL_split v r rs (Nat.lt_of_succ_lt_succ h))

theorem sE_drop : forall (r : Nat) (rs : List (List Bool)), r < rs.length ->
    sE (encR (dropR r rs)) = encR (dropR (r + 1) rs)
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, v :: rs, _ => sE_enc v (encR rs)
  | r + 1, _ :: rs, h => sE_drop r rs (Nat.lt_of_succ_lt_succ h)

theorem tr_dp (a : Nat) : forall b : Nat, dp b (tr (a + b)) = tr a
  | 0 => dp0 (tr a)
  | b + 1 => tr_dp a b

theorem tk_app : forall (A B : List Bool), tk A.length (A ++ B) = A
  | [], B => Found.Pnp241.tk0 B
  | b :: A, B => congrArg (b :: ·) (tk_app A B)

def WR (z : List Bool) : Prop :=
  Exists fun r : Nat => Exists fun v : List Bool => Exists fun rs : List (List Bool) =>
    r < rs.length /\ z = enc (tr r) (enc v (encR rs))

def xsF (z : List Bool) : List Bool := sE (sE z)
def vF (z : List Bool) : List Bool := fE (sE z)
def inF (z : List Bool) : List Bool := enc (fE z) (xsF z)
def dF (z : List Bool) : List Bool := walkF (inF z)
def sufF (z : List Bool) : List Bool := enc (vF z) (sE (dF z))
def kkF (z : List Bool) : List Bool := dp (dF z).length (tr (xsF z).length)
def kzF (z : List Bool) : Nat := (kkF z).length
def writeF (z : List Bool) : List Bool := tk (kzF z) (xsF z) ++ sufF z

theorem vals (r : Nat) (v : List Bool) (rs : List (List Bool)) (h : r < rs.length) :
    xsF (enc (tr r) (enc v (encR rs))) = encR rs /\ vF (enc (tr r) (enc v (encR rs))) = v /\
    inF (enc (tr r) (enc v (encR rs))) = enc (tr r) (encR rs) /\
    dF (enc (tr r) (enc v (encR rs))) = encR (dropR r rs) := by
  have hx : xsF (enc (tr r) (enc v (encR rs))) = encR rs := by
    show sE (sE (enc (tr r) (enc v (encR rs)))) = _
    rw [sE_enc, sE_enc]
  have hv : vF (enc (tr r) (enc v (encR rs))) = v := by
    show fE (sE (enc (tr r) (enc v (encR rs)))) = _
    rw [sE_enc, fE_enc]
  have hi : inF (enc (tr r) (enc v (encR rs))) = enc (tr r) (encR rs) := by
    show enc (fE (enc (tr r) (enc v (encR rs)))) (xsF (enc (tr r) (enc v (encR rs)))) = _
    rw [fE_enc, hx]
  refine And.intro hx (And.intro hv (And.intro hi ?_))
  show walkF (inF (enc (tr r) (enc v (encR rs)))) = _
  rw [hi]
  exact walk_val r rs (Nat.le_of_lt h)

theorem lenR (r : Nat) (rs : List (List Bool)) :
    (encR rs).length = (encR (takeR r rs)).length + (encR (dropR r rs)).length := by
  have e := congrArg (fun l => (encR l).length) (split_R r rs)
  show (encR rs).length = _
  rw [<- e]
  show (encR (takeR r rs ++ dropR r rs)).length = _
  rw [encR_app, len_app']

theorem kk_val (r : Nat) (v : List Bool) (rs : List (List Bool)) (h : r < rs.length) :
    kkF (enc (tr r) (enc v (encR rs))) = tr (encR (takeR r rs)).length := by
  have hv := vals r v rs h
  show dp (dF (enc (tr r) (enc v (encR rs)))).length (tr (xsF (enc (tr r) (enc v (encR rs)))).length) = _
  rw [hv.2.2.2, hv.1, lenR r rs]
  exact tr_dp _ _

theorem write_val (r : Nat) (v : List Bool) (rs : List (List Bool)) (h : r < rs.length) :
    writeF (enc (tr r) (enc v (encR rs))) = encR (updL rs r v) := by
  have hv := vals r v rs h
  have hk : kzF (enc (tr r) (enc v (encR rs))) = (encR (takeR r rs)).length := by
    show (kkF _).length = _
    rw [kk_val r v rs h, tr_len]
  show tk (kzF _) (xsF _) ++ enc (vF _) (sE (dF _)) = _
  rw [hk, hv.1, hv.2.1, hv.2.2.2, sE_drop r rs h, updL_split v r rs h, encR_app]
  have e2 : encR rs = encR (takeR r rs) ++ encR (dropR r rs) := by
    rw [<- encR_app, split_R]
  rw [e2, tk_app]
  rfl

theorem wr_isE (z : List Bool) (h : WR z) : IsE z :=
  match h with
  | Exists.intro r (Exists.intro _ (Exists.intro _ hr)) => Exists.intro (tr r) (Exists.intro _ hr.2)

theorem wr_isE2 (z : List Bool) (h : WR z) : IsE (sE z) :=
  match h with
  | Exists.intro r (Exists.intro v (Exists.intro rs hr)) => by
    rw [hr.2, sE_enc]; exact Exists.intro v (Exists.intro _ rfl)

theorem cf_write : CompF WR writeF := by
  have cF1 : CompF WR fE := cf_mono IsE WR fE cf_fst wr_isE
  have cS1 : CompF WR sE := cf_mono IsE WR sE cf_drop wr_isE
  have cX : CompF WR xsF := cf_comp WR IsE sE sE cS1 cf_drop wr_isE2
  have cV : CompF WR vF := cf_comp WR IsE sE fE cS1 cf_fst wr_isE2
  have cIn : CompF WR inF := cf_cons2 WR fE xsF cF1 cX
  have cD : CompF WR dF := cf_comp WR RR inF walkF cIn cf_walk (fun z hz =>
    match hz with
    | Exists.intro r (Exists.intro v (Exists.intro rs hr)) => by
      rw [hr.2, (vals r v rs hr.1).2.2.1]
      exact Exists.intro r (Exists.intro rs (And.intro hr.1 rfl)))
  have cD1 : CompF WR (fun z => sE (dF z)) := cf_comp WR IsE dF sE cD cf_drop (fun z hz =>
    match hz with
    | Exists.intro r (Exists.intro v (Exists.intro rs hr)) => by
      rw [hr.2, (vals r v rs hr.1).2.2.2]
      exact ise_drop r rs hr.1)
  have cSuf : CompF WR sufF := cf_cons2 WR vF (fun z => sE (dF z)) cV cD1
  have cLD : CompF WR (fun z => tr (dF z).length) :=
    cf_comp WR (fun _ => True) dF (fun y => tr y.length) cD (cf_len _) (fun _ _ => True.intro)
  have cLX : CompF WR (fun z => tr (xsF z).length) :=
    cf_comp WR (fun _ => True) xsF (fun y => tr y.length) cX (cf_len _) (fun _ _ => True.intro)
  have cK : CompF WR kkF :=
    cf_dp2 WR (fun z => tr (dF z).length) (fun z => tr (xsF z).length) cLD cLX (fun z => (dF z).length) (fun _ _ => rfl)
  have cPre : CompF WR (fun z => tk (kzF z) (xsF z)) :=
    cf_tk2 WR kkF xsF cK cX kzF (fun z hz =>
      match hz with
      | Exists.intro r (Exists.intro v (Exists.intro rs hr)) => by
        show kkF z = tr (kkF z).length
        rw [hr.2, kk_val r v rs hr.1, tr_len])
  exact cf_app2 WR _ sufF cPre cSuf

end Found.Pnp244

#print axioms Found.Pnp244.split_R
#print axioms Found.Pnp244.encR_app
#print axioms Found.Pnp244.updL_split
#print axioms Found.Pnp244.sE_drop
#print axioms Found.Pnp244.tr_dp
#print axioms Found.Pnp244.tk_app
#print axioms Found.Pnp244.write_val
#print axioms Found.Pnp244.cf_write
#print axioms Found.Pnp244.vals
#print axioms Found.Pnp244.lenR
#print axioms Found.Pnp244.kk_val
#print axioms Found.Pnp244.wr_isE
#print axioms Found.Pnp244.wr_isE2
