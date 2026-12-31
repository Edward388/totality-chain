/-
  T330 piece 248. found/Pnp248 -- the pop candidate of the universal step (route W, W3 step
  U2 (d4)).

  After the tag bits a pop instruction carries four unary fields r e z o. The candidate reads
  register r, writes back its tail (dp 1), and selects the next counter: e when the register
  is empty, z when its head is false, o when its head is true (two Pnp241 selections on the
  length and the lead of tk 1 of the register).
    * upd_same: writing back the value already there changes nothing;
    * popO, cf_popO: computed on SR (Owf219.CompF);
    * pop_core, pop_val: popO (SE pc P rs) is the coded Pnp239.popD state.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp247

namespace Found.Pnp248

open Found.Pnp20 (Ins nthI)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead cf_lead)
open Found.Owf219 (CompF cf_comp)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_cons2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Pnp238 (readUn unC read_un encP app_assoc')
open Found.Pnp239 (nthR updL popD)
open Found.Pnp240 (dp0 cf_ru2)
open Found.Pnp241 (tk0 selE sel_le sel_gt)
open Found.Pnp242 (dropI)
open Found.Pnp243 (encR read_val)
open Found.Pnp244 (writeF write_val)
open Found.Pnp245 (nth_split nth_lt)
open Found.Pnp246 (SE SR pcE rE wE se_vals lead_le w_len ru2_len cf_rE cf_wE)
open Found.Pnp247 (lead_unC w_code cf_lf cf_writeAt curE cf_curE outS)

theorem upd_same : forall (rs : List (List Bool)) (r : Nat), r < rs.length -> updL rs r (nthR rs r) = rs
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | w :: rs, r + 1, h => congrArg (w :: ·) (upd_same rs r (Nat.lt_of_succ_lt_succ h))

def w1 (z : List Bool) : List Bool := (readUn (wE z)).2
def w2 (z : List Bool) : List Bool := (readUn (w1 z)).2
def w3 (z : List Bool) : List Bool := (readUn (w2 z)).2
def hdE (z : List Bool) : List Bool := tk 1 (curE z)
def npc (z : List Bool) : List Bool :=
  selE (tr (lead (w1 z))) (selE (tr (lead (w2 z))) (tr (lead (w3 z))) (lead (hdE z)) 0) (hdE z).length 0
def popO (z : List Bool) : List Bool :=
  enc (npc z) (writeF (enc (tr (lead (wE z))) (enc (dp 1 (curE z)) (rE z))))

theorem wE_bound (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    (wE (SE pc P rs)).length <= (encP P).length := w_len pc P rs h

theorem cf_popO : CompF SR popO := by
  have c1 : CompF SR w1 := cf_comp SR (fun _ => True) wE _ cf_wE (cf_ru2 _) (fun _ _ => True.intro)
  have c2 : CompF SR w2 := cf_comp SR (fun _ => True) w1 _ c1 (cf_ru2 _) (fun _ _ => True.intro)
  have c3 : CompF SR w3 := cf_comp SR (fun _ => True) w2 _ c2 (cf_ru2 _) (fun _ _ => True.intro)
  have cH : CompF SR hdE := cf_tk2 SR (fun _ => tr 1) curE (cf_one SR) cf_curE (fun _ => 1) (fun _ _ => rfl)
  have cB : CompF SR (fun z => tr (lead (hdE z))) := cf_lf hdE cH
  have cN : CompF SR (fun z => tr (hdE z).length) :=
    cf_comp SR (fun _ => True) hdE (fun y => tr y.length) cH (cf_len _) (fun _ _ => True.intro)
  have c0 : CompF SR (fun _ => tr 0) := cf_nil SR
  have inner : CompF SR (fun z => selE (tr (lead (w2 z))) (tr (lead (w3 z))) (lead (hdE z)) 0) :=
    cf_selS SR _ _ (fun z => lead (hdE z)) (fun _ => 0) (cf_lf w2 c2) (cf_lf w3 c3) cB c0
  have cP : CompF SR npc :=
    cf_selS SR _ _ (fun z => (hdE z).length) (fun _ => 0) (cf_lf w1 c1) inner cN c0
  have cD : CompF SR (fun z => dp 1 (curE z)) := cf_dp2 SR (fun _ => tr 1) curE (cf_one SR) cf_curE (fun _ => 1) (fun _ _ => rfl)
  exact cf_cons2 SR npc _ cP (cf_writeAt wE (fun z => dp 1 (curE z)) cf_wE cD wE_bound)

theorem pop_core (rs : List (List Bool)) (r e zz o : Nat) (hr : r < rs.length) :
    forall c : List Bool, c = nthR rs r ->
    enc (selE (tr e) (selE (tr zz) (tr o) (lead (tk 1 c)) 0) (tk 1 c).length 0) (encR (updL rs r (dp 1 c))) =
      outS (popD rs r e zz o c)
  | [], hc => by
    show enc (selE (tr e) (selE (tr zz) (tr o) (lead (tk 1 [])) 0) 0 0) (encR (updL rs r (dp 1 []))) = _
    rw [sel_le _ _ 0 0 (Nat.le_refl 0)]
    show enc (tr e) (encR (updL rs r [])) = enc (tr e) (encR rs)
    rw [hc, upd_same rs r hr]
  | false :: t, hc => by
    have h1 : tk 1 (false :: t) = [false] := by show false :: tk 0 t = [false]; rw [tk0]
    rw [h1]
    show enc (selE (tr e) (selE (tr zz) (tr o) 0 0) 1 0) (encR (updL rs r (dp 1 (false :: t)))) = _
    rw [sel_gt _ _ 1 0 (Nat.lt_succ_self 0), sel_le _ _ 0 0 (Nat.le_refl 0)]
    show enc (tr zz) (encR (updL rs r (dp 0 t))) = enc (tr zz) (encR (updL rs r t))
    rw [dp0]
  | true :: t, hc => by
    have h1 : tk 1 (true :: t) = [true] := by show true :: tk 0 t = [true]; rw [tk0]
    rw [h1]
    show enc (selE (tr e) (selE (tr zz) (tr o) 1 0) 1 0) (encR (updL rs r (dp 1 (true :: t)))) = _
    rw [sel_gt _ _ 1 0 (Nat.lt_succ_self 0), sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
    show enc (tr o) (encR (updL rs r (dp 0 t))) = enc (tr o) (encR (updL rs r t))
    rw [dp0]

theorem pop_val (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length)
    (hl : (encP P).length < rs.length) (r e zz o : Nat) (hn : nthI P pc = some (.pop r e zz o)) :
    popO (SE pc P rs) = outS (popD rs r e zz o (nthR rs r)) := by
  have hlt : pc < P.length := nth_lt P pc _ hn
  have ⟨i, hi, hc⟩ := nth_split pc P hlt
  rw [hn] at hi
  cases hi
  have hw : wE (SE pc P rs) = unC r ++ (unC e ++ (unC zz ++ (unC o ++ encP (dropI (pc + 1) P)))) := by
    refine w_code pc P rs false true _ h ?_
    rw [hc]
    show false :: true :: ((unC r ++ (unC e ++ (unC zz ++ unC o))) ++ encP (dropI (pc + 1) P)) = _
    rw [app_assoc', app_assoc', app_assoc']
  have hr : lead (wE (SE pc P rs)) = r := by rw [hw]; exact lead_unC r _
  have hrl : r < rs.length := by
    rw [<- hr]; exact Nat.lt_of_le_of_lt (Nat.le_trans (lead_le _) (w_len pc P rs h)) hl
  have hv := se_vals pc P rs h
  have hw1 : w1 (SE pc P rs) = unC e ++ (unC zz ++ (unC o ++ encP (dropI (pc + 1) P))) := by
    show (readUn (wE (SE pc P rs))).2 = _
    rw [hw, read_un]
  have hw2 : w2 (SE pc P rs) = unC zz ++ (unC o ++ encP (dropI (pc + 1) P)) := by
    show (readUn (w1 (SE pc P rs))).2 = _
    rw [hw1, read_un]
  have hw3 : w3 (SE pc P rs) = unC o ++ encP (dropI (pc + 1) P) := by
    show (readUn (w2 (SE pc P rs))).2 = _
    rw [hw2, read_un]
  have hcur : curE (SE pc P rs) = nthR rs r := by
    show Found.Pnp243.readF (enc (tr (lead (wE (SE pc P rs)))) (rE (SE pc P rs))) = _
    rw [hr, hv.2.2.1]
    exact read_val r rs hrl
  show enc (selE (tr (lead (w1 (SE pc P rs)))) (selE (tr (lead (w2 (SE pc P rs)))) (tr (lead (w3 (SE pc P rs))))
      (lead (tk 1 (curE (SE pc P rs)))) 0) (tk 1 (curE (SE pc P rs))).length 0)
    (writeF (enc (tr (lead (wE (SE pc P rs)))) (enc (dp 1 (curE (SE pc P rs))) (rE (SE pc P rs))))) = _
  rw [hw1, hw2, hw3, lead_unC, lead_unC, lead_unC, hcur, hr, hv.2.2.1, write_val r _ rs hrl]
  exact pop_core rs r e zz o hrl (nthR rs r) rfl

end Found.Pnp248

#print axioms Found.Pnp248.upd_same
#print axioms Found.Pnp248.cf_popO
#print axioms Found.Pnp248.pop_core
#print axioms Found.Pnp248.pop_val
#print axioms Found.Pnp248.wE_bound
