/-
  T330 piece 247. found/Pnp247 -- the push, jump and halt candidates of the universal step
  (route W, W3 step U2 (d3)).

  On a coded state SE pc P rs (Pnp246) the step computes, from the fields after the two tag
  bits, one candidate next state per kind of instruction; each is computed on all of SR, and
  equals the coded next state when the instruction at pc has that kind.
    * lead_unC, w_push, w_pop, w_jmp: the fields after the tag bits;
    * rd_ok, wr_ok, cf_readAt, cf_writeAt: reads and writes at a register named in the code;
    * pushO, jmpO, haltO with cf_pushO, cf_jmpO, cf_haltO and push_val, jmp_val, halt_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp246

namespace Found.Pnp247

open Found.Pnp20 (Ins nthI)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf308 (lead cf_lead)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2)
open Found.Pnp238 (readUn unC read_un encI encP app_assoc')
open Found.Pnp239 (nthR updL)
open Found.Pnp240 (dp0 cf_ru2)
open Found.Pnp241 (tk0 wF)
open Found.Pnp242 (dropI)
open Found.Pnp243 (encR RR readF read_val cf_read)
open Found.Pnp244 (WR writeF write_val cf_write)
open Found.Pnp245 (nth_split nth_end)
open Found.Pnp246 (SE SR pcE pE rE codeE wE se_vals lead_le w_len sr_rr sr_wr cf_pcE cf_rE cf_wE)

theorem lead_unC : forall (r : Nat) (l : List Bool), lead (unC r ++ l) = r
  | 0, _ => rfl
  | r + 1, l => congrArg (fun k => k + 1) (lead_unC r l)

theorem w_code (pc : Nat) (P : List Ins) (rs : List (List Bool)) (a b : Bool) (x : List Bool)
    (h : pc <= P.length) (hc : encP (dropI pc P) = a :: b :: x) : wE (SE pc P rs) = x := by
  show dp 1 (dp 1 (codeE (SE pc P rs))) = x
  rw [(se_vals pc P rs h).2.2.2, hc]
  exact dp0 x

/-- Reads at a register named by the lead of a part no longer than the program code. -/
theorem rd_ok (f : List Bool -> List Bool)
    (hf : forall pc P rs, pc <= P.length -> (f (SE pc P rs)).length <= (encP P).length) :
    forall z, SR z -> RR (enc (tr (lead (f z))) (rE z)) := fun z hz =>
  match hz with
  | Exists.intro pc (Exists.intro P (Exists.intro rs hr)) => by
    rw [hr.2.2, (se_vals pc P rs hr.1).2.2.1]
    exact sr_rr P rs hr.2.1 _ (Nat.le_trans (lead_le _) (hf pc P rs hr.1))

theorem wr_ok (f v : List Bool -> List Bool)
    (hf : forall pc P rs, pc <= P.length -> (f (SE pc P rs)).length <= (encP P).length) :
    forall z, SR z -> WR (enc (tr (lead (f z))) (enc (v z) (rE z))) := fun z hz =>
  match hz with
  | Exists.intro pc (Exists.intro P (Exists.intro rs hr)) => by
    rw [hr.2.2, (se_vals pc P rs hr.1).2.2.1]
    exact sr_wr P rs hr.2.1 _ (Nat.le_trans (lead_le _) (hf pc P rs hr.1)) _

theorem cf_lf (f : List Bool -> List Bool) (cf : CompF SR f) : CompF SR (fun z => tr (lead (f z))) :=
  cf_comp SR (fun _ => True) f (fun y => tr (lead y)) cf (cf_lead _) (fun _ _ => True.intro)

theorem cf_readAt (f : List Bool -> List Bool) (cf : CompF SR f)
    (hf : forall pc P rs, pc <= P.length -> (f (SE pc P rs)).length <= (encP P).length) :
    CompF SR (fun z => readF (enc (tr (lead (f z))) (rE z))) :=
  cf_comp SR RR (fun z => enc (tr (lead (f z))) (rE z)) readF
    (cf_cons2 SR _ rE (cf_lf f cf) cf_rE) cf_read (rd_ok f hf)

theorem cf_writeAt (f v : List Bool -> List Bool) (cf : CompF SR f) (cv : CompF SR v)
    (hf : forall pc P rs, pc <= P.length -> (f (SE pc P rs)).length <= (encP P).length) :
    CompF SR (fun z => writeF (enc (tr (lead (f z))) (enc (v z) (rE z)))) :=
  cf_comp SR WR (fun z => enc (tr (lead (f z))) (enc (v z) (rE z))) writeF
    (cf_cons2 SR _ _ (cf_lf f cf) (cf_cons2 SR v rE cv cf_rE)) cf_write (wr_ok f v hf)

def curE (z : List Bool) : List Bool := readF (enc (tr (lead (wE z))) (rE z))
def pushV (z : List Bool) : List Bool := tk 1 (readUn (wE z)).2 ++ curE z
def pushO (z : List Bool) : List Bool :=
  enc (true :: pcE z) (writeF (enc (tr (lead (wE z))) (enc (pushV z) (rE z))))
def jmpO (z : List Bool) : List Bool := enc (tr (lead (wE z))) (rE z)
def haltO (z : List Bool) : List Bool := enc (pcE z) (rE z)

theorem wE_bound (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    (wE (SE pc P rs)).length <= (encP P).length := w_len pc P rs h

theorem cf_curE : CompF SR curE := cf_readAt wE cf_wE wE_bound

theorem cf_pushV : CompF SR pushV := by
  have c1 : CompF SR (fun z => (readUn (wE z)).2) :=
    cf_comp SR (fun _ => True) wE _ cf_wE (cf_ru2 _) (fun _ _ => True.intro)
  have c2 : CompF SR (fun z => tk 1 (readUn (wE z)).2) :=
    cf_tk2 SR (fun _ => tr 1) _ (cf_one SR) c1 (fun _ => 1) (fun _ _ => rfl)
  exact cf_app2 SR _ curE c2 cf_curE

theorem cf_pushO : CompF SR pushO := by
  have cT : CompF SR (fun z => true :: pcE z) :=
    cf_ext SR _ _ (cf_app2 SR (fun _ => tr 1) pcE (cf_one SR) cf_pcE) (fun _ _ => rfl)
  exact cf_cons2 SR _ _ cT (cf_writeAt wE pushV cf_wE cf_pushV wE_bound)

theorem cf_jmpO : CompF SR jmpO := cf_cons2 SR _ rE (cf_lf wE cf_wE) cf_rE

theorem cf_haltO : CompF SR haltO := cf_cons2 SR pcE rE cf_pcE cf_rE

/-- The coded next state. -/
def outS (s : Found.Pnp239.St) : List Bool := enc (tr s.1) (encR s.2)

theorem push_val (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length)
    (hl : (encP P).length < rs.length) (r : Nat) (b : Bool) (hn : nthI P pc = some (.push r b)) :
    pushO (SE pc P rs) = outS (pc + 1, updL rs r (b :: nthR rs r)) := by
  have hlt : pc < P.length := Found.Pnp245.nth_lt P pc _ hn
  have ⟨i, hi, hc⟩ := nth_split pc P hlt
  rw [hn] at hi
  cases hi
  have hw : wE (SE pc P rs) = unC r ++ ([b] ++ encP (dropI (pc + 1) P)) := by
    refine w_code pc P rs false false _ h ?_
    rw [hc]
    show false :: false :: ((unC r ++ [b]) ++ encP (dropI (pc + 1) P)) = _
    rw [app_assoc']
  have hr : lead (wE (SE pc P rs)) = r := by rw [hw]; exact lead_unC r _
  have hrl : r < rs.length := by
    rw [<- hr]; exact Nat.lt_of_le_of_lt (Nat.le_trans (lead_le _) (w_len pc P rs h)) hl
  have hv := se_vals pc P rs h
  have hcur : curE (SE pc P rs) = nthR rs r := by
    show readF (enc (tr (lead (wE (SE pc P rs)))) (rE (SE pc P rs))) = _
    rw [hr, hv.2.2.1]
    exact read_val r rs hrl
  have hb : tk 1 (readUn (wE (SE pc P rs))).2 = [b] := by
    rw [hw, read_un]
    show b :: tk 0 (encP (dropI (pc + 1) P)) = [b]
    rw [tk0]
  show enc (true :: pcE (SE pc P rs)) (writeF (enc (tr (lead (wE (SE pc P rs))))
    (enc (tk 1 (readUn (wE (SE pc P rs))).2 ++ curE (SE pc P rs)) (rE (SE pc P rs))))) = _
  rw [hb, hcur, hr, hv.1, hv.2.2.1, write_val r _ rs hrl]
  rfl

theorem jmp_val (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length)
    (l : Nat) (hn : nthI P pc = some (.jmp l)) :
    jmpO (SE pc P rs) = outS (l, rs) := by
  have hlt : pc < P.length := Found.Pnp245.nth_lt P pc _ hn
  have ⟨i, hi, hc⟩ := nth_split pc P hlt
  rw [hn] at hi
  cases hi
  have hw : wE (SE pc P rs) = unC l ++ encP (dropI (pc + 1) P) := by
    refine w_code pc P rs true false _ h ?_
    rw [hc]
    rfl
  show enc (tr (lead (wE (SE pc P rs)))) (rE (SE pc P rs)) = _
  rw [hw, lead_unC, (se_vals pc P rs h).2.2.1]
  rfl

theorem halt_val (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    haltO (SE pc P rs) = outS (pc, rs) := by
  show enc (pcE (SE pc P rs)) (rE (SE pc P rs)) = _
  rw [(se_vals pc P rs h).1, (se_vals pc P rs h).2.2.1]
  rfl

end Found.Pnp247

#print axioms Found.Pnp247.lead_unC
#print axioms Found.Pnp247.w_code
#print axioms Found.Pnp247.rd_ok
#print axioms Found.Pnp247.wr_ok
#print axioms Found.Pnp247.cf_readAt
#print axioms Found.Pnp247.cf_writeAt
#print axioms Found.Pnp247.cf_curE
#print axioms Found.Pnp247.cf_pushO
#print axioms Found.Pnp247.cf_jmpO
#print axioms Found.Pnp247.cf_haltO
#print axioms Found.Pnp247.push_val
#print axioms Found.Pnp247.jmp_val
#print axioms Found.Pnp247.halt_val
#print axioms Found.Pnp247.cf_lf
#print axioms Found.Pnp247.wE_bound
#print axioms Found.Pnp247.cf_pushV
