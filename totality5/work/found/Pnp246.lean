/-
  T330 piece 246. found/Pnp246 -- the coded state of the universal step and its parts
  (route W, W3 step U2 (d2)).

  A state of the interpreted machine is coded as SE pc P rs = enc (1^pc) (enc (encP P) (encR rs)).
  The invariant SR asks pc <= |P| and that the register list is longer than the program code,
  so that every number read from the code names an existing register.
    * SE, SR, pcE, pE, rE, codeE, wE and their values;
    * dp_len, lead_le, ru2_len: lengths only go down;
    * cf_pcE, cf_pE, cf_rE, cf_codeE, cf_wE: the parts are computed on SR (Owf219.CompF);
    * sr_rr, sr_wr: any number at most the code length gives a valid register read or write.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp245
import found.Pnp244

namespace Found.Pnp246

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf308 (lead)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Pnp238 (readUn encP)
open Found.Pnp240 (dp0 ru2)
open Found.Pnp241 (wF)
open Found.Pnp242 (dropI FR fetchF fetch_val cf_fetch len_drop)
open Found.Pnp243 (encR RR)
open Found.Pnp244 (WR)

def SE (pc : Nat) (P : List Ins) (rs : List (List Bool)) : List Bool := enc (tr pc) (enc (encP P) (encR rs))

def SR (z : List Bool) : Prop :=
  Exists fun pc : Nat => Exists fun P : List Ins => Exists fun rs : List (List Bool) =>
    pc <= P.length /\ (encP P).length < rs.length /\ z = SE pc P rs

def pcE (z : List Bool) : List Bool := fE z
def pE (z : List Bool) : List Bool := fE (sE z)
def rE (z : List Bool) : List Bool := sE (sE z)
def codeE (z : List Bool) : List Bool := fetchF (enc (pcE z) (pE z))
def wE (z : List Bool) : List Bool := wF (codeE z)

theorem se_vals (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    pcE (SE pc P rs) = tr pc /\ pE (SE pc P rs) = encP P /\ rE (SE pc P rs) = encR rs /\
    codeE (SE pc P rs) = encP (dropI pc P) := by
  have h1 : pcE (SE pc P rs) = tr pc := fE_enc _ _
  have h2 : pE (SE pc P rs) = encP P := by
    show fE (sE (enc (tr pc) (enc (encP P) (encR rs)))) = _
    rw [sE_enc, fE_enc]
  have h3 : rE (SE pc P rs) = encR rs := by
    show sE (sE (enc (tr pc) (enc (encP P) (encR rs)))) = _
    rw [sE_enc, sE_enc]
  refine And.intro h1 (And.intro h2 (And.intro h3 ?_))
  show fetchF (enc (pcE (SE pc P rs)) (pE (SE pc P rs))) = _
  rw [h1, h2]
  exact fetch_val pc P h

theorem dp_len : forall (n : Nat) (l : List Bool), (dp n l).length <= l.length
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: l => Nat.le_trans (dp_len n l) (Nat.le_succ _)

theorem lead_le : forall l : List Bool, lead l <= l.length
  | [] => Nat.le_refl _
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le l)

theorem ru2_len (l : List Bool) : (readUn l).2.length <= l.length := by
  rw [ru2]
  exact Nat.le_trans (dp_len 1 _) (dp_len _ _)

theorem sr_isE (z : List Bool) (h : SR z) : IsE z :=
  match h with
  | Exists.intro pc (Exists.intro _ (Exists.intro _ hr)) => Exists.intro (tr pc) (Exists.intro _ hr.2.2)

theorem sr_isE2 (z : List Bool) (h : SR z) : IsE (sE z) :=
  match h with
  | Exists.intro pc (Exists.intro P (Exists.intro rs hr)) => by
    rw [hr.2.2]
    show IsE (sE (enc (tr pc) (enc (encP P) (encR rs))))
    rw [sE_enc]
    exact Exists.intro (encP P) (Exists.intro (encR rs) rfl)

theorem cf_pcE : CompF SR pcE := cf_mono IsE SR fE cf_fst sr_isE

theorem cf_s1 : CompF SR sE := cf_mono IsE SR sE cf_drop sr_isE

theorem cf_pE : CompF SR pE := cf_comp SR IsE sE fE cf_s1 cf_fst sr_isE2

theorem cf_rE : CompF SR rE := cf_comp SR IsE sE sE cf_s1 cf_drop sr_isE2

theorem cf_codeE : CompF SR codeE :=
  cf_comp SR FR (fun z => enc (pcE z) (pE z)) fetchF (cf_cons2 SR pcE pE cf_pcE cf_pE) cf_fetch
    (fun z hz =>
      match hz with
      | Exists.intro pc (Exists.intro P (Exists.intro rs hr)) => by
        rw [hr.2.2, (se_vals pc P rs hr.1).1, (se_vals pc P rs hr.1).2.1]
        exact Exists.intro pc (Exists.intro P (And.intro hr.1 rfl)))

theorem cf_wE : CompF SR wE := by
  have c1 := Found.Owf275.cf_dp2 SR (fun _ => tr 1) codeE (Found.Owf274.cf_one SR) cf_codeE (fun _ => 1) (fun _ _ => rfl)
  exact Found.Owf275.cf_dp2 SR (fun _ => tr 1) (fun z => dp 1 (codeE z)) (Found.Owf274.cf_one SR) c1 (fun _ => 1) (fun _ _ => rfl)

theorem w_len (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    (wE (SE pc P rs)).length <= (encP P).length := by
  show (dp 1 (dp 1 (codeE (SE pc P rs)))).length <= _
  rw [(se_vals pc P rs h).2.2.2]
  exact Nat.le_trans (dp_len 1 _) (Nat.le_trans (dp_len 1 _) (len_drop pc P))

theorem sr_rr (P : List Ins) (rs : List (List Bool)) (hl : (encP P).length < rs.length)
    (n : Nat) (hn : n <= (encP P).length) : RR (enc (tr n) (encR rs)) :=
  Exists.intro n (Exists.intro rs (And.intro (Nat.lt_of_le_of_lt hn hl) rfl))

theorem sr_wr (P : List Ins) (rs : List (List Bool)) (hl : (encP P).length < rs.length)
    (n : Nat) (hn : n <= (encP P).length) (v : List Bool) : WR (enc (tr n) (enc v (encR rs))) :=
  Exists.intro n (Exists.intro v (Exists.intro rs (And.intro (Nat.lt_of_le_of_lt hn hl) rfl)))

end Found.Pnp246

#print axioms Found.Pnp246.se_vals
#print axioms Found.Pnp246.dp_len
#print axioms Found.Pnp246.lead_le
#print axioms Found.Pnp246.ru2_len
#print axioms Found.Pnp246.cf_pcE
#print axioms Found.Pnp246.cf_pE
#print axioms Found.Pnp246.cf_rE
#print axioms Found.Pnp246.cf_codeE
#print axioms Found.Pnp246.cf_wE
#print axioms Found.Pnp246.w_len
#print axioms Found.Pnp246.sr_rr
#print axioms Found.Pnp246.sr_wr
#print axioms Found.Pnp246.sr_isE
#print axioms Found.Pnp246.sr_isE2
#print axioms Found.Pnp246.cf_s1
