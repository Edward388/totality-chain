/-
  T330 piece 3175. found/Pnp3175 -- H67 route (i), MagU piece MU3c-28b-6r3: the round query and the loop query on the
  wider round domain. With the context ctxF0 (Pnp3174) the query list qsF0 is one program on round inputs in QIn0 whose
  seed read is a coded list (RG0, cf_qsFG0); the seed reader is a program on QIn0 (cf_gR0). Under NPinP (a theorem
  hypothesis, never an axiom) the round query (cf_roundQG0) and the loop query qL0 after reG (cf_qLG0) are one program
  there, and on the old domain they equal the queries of Pnp3149/Pnp3156 (qsF0_eq, qL0_eq).
    * qin0_fst, cf_gR0, cf_hR0, RG0, rg0_of, qsF0, cf_qsFG0, cf_roundQG0, qL0, cf_qLG0, qsF0_eq, qL0_eq.
  CIC dependence: none.
-/
import found.Pnp3174
import found.Pnp3162
namespace Found.Pnp3175
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp1001 (mapR)
open Found.Pnp3125 (wrapW cf_mapW)
open Found.Pnp3147 (QIn ctxF)
open Found.Pnp3149 (qsF rm_wrapW)
open Found.Pnp3151 (mapW_cl rm_ans)
open Found.Pnp3035 (NPinP)
open Found.Pnp3160 (gR hR xG cf_xG xG_le)
open Found.Pnp3174 (QIn0 ctxF0 cf_ctxF0 ctxF0_eq qin0_of)
open LibAccFqRounds (mapL)

theorem qin0_fst (z : List Bool) (hz : QIn0 z) : fET z = tr (fET z).length := by
  have ⟨m, _, _, _, _, _, _, _, e, _⟩ := hz
  rw [e, fET_enc, tr_len]

/-- **the seed reader is a program on QIn0.** -/
theorem cf_gR0 : CompF QIn0 gR :=
  Found.Pnp2182.cf_fldV QIn0 xG fET (fun z => (fET z).length) (cf_mono _ _ xG cf_xG (fun _ _ => True.intro))
    (cf_mono _ _ fET cf_fET (fun _ _ => True.intro)) qin0_fst .x (fun z _ => xG_le z)

/-- round inputs in QIn0 whose seed read is a coded list. -/
def RG0 (z : List Bool) : Prop := QIn0 z /\ Exists fun ws : List (List Bool) => gR z = cList (fun y => y) ws

theorem rg0_of (z : List Bool) (h : Found.Pnp3162.RG z) : RG0 z := ⟨qin0_of z h.1, h.2⟩

/-- **the threshold reader is a program everywhere.** -/
theorem cf_hR0 : CompF (fun _ => True) (fun z => tr (hR z)) :=
  cf_comp (fun _ => True) (fun _ => True) (fun z => fET (Found.Pnp2181.sET (Found.Pnp2181.sET (Found.Pnp2181.sET
      (Found.Pnp2181.sET (fET (Found.Pnp2181.sET (Found.Pnp2181.sET z)))))))) (fun w => tr w.length)
    (Found.Pnp3127.cf_c _ fET (Found.Pnp3127.cf_c _ Found.Pnp2181.sET (Found.Pnp3127.cf_c _ Found.Pnp2181.sET
      (Found.Pnp3127.cf_c _ Found.Pnp2181.sET (Found.Pnp3127.cf_c _ Found.Pnp2181.sET (Found.Pnp3127.cf_c _ fET
      (Found.Pnp3127.cf_c Found.Pnp2181.sET Found.Pnp2181.sET Found.Pnp2181.cf_sET Found.Pnp2181.cf_sET) cf_fET)
      Found.Pnp2181.cf_sET) Found.Pnp2181.cf_sET) Found.Pnp2181.cf_sET) Found.Pnp2181.cf_sET) cf_fET)
    (Found.Owf222.cf_len _) (fun _ _ => True.intro)

/-- the round query list with ctxF0. -/
def qsF0 (gF : List Bool -> List Bool) (z : List Bool) : List Bool := enc [] (enc (mapR wrapW [] (enc (ctxF0 z) (enc (gF z) []))) [])

theorem cf_qsFG0 : CompF RG0 (qsF0 gR) := by
  have cI : CompF RG0 (fun z => enc (ctxF0 z) (enc (gR z) [])) :=
    cf_cons2 RG0 _ _ (cf_mono _ _ _ cf_ctxF0 (fun _ h => h.1))
      (cf_cons2 RG0 _ _ (cf_mono _ _ _ cf_gR0 (fun _ h => h.1)) (Found.Owf222.cf_nil _))
  have cM : CompF RG0 (fun z => mapR wrapW [] (enc (ctxF0 z) (enc (gR z) []))) :=
    cf_comp RG0 _ (fun z => enc (ctxF0 z) (enc (gR z) [])) (mapR wrapW []) cI (cf_mapW (.add (.add .x .x) (.add .x .x)))
      (fun z hz => by
        have ⟨ws, e⟩ := hz.2
        show Found.Pnp1001.RM Found.Pnp3122.Ctx Found.Pnp3125.CtxOK wrapW _ (enc (ctxF0 z) (enc (gR z) []))
        rw [e]
        exact rm_wrapW _ _ _ _ _ _ ws)
  exact cf_cons2 RG0 _ _ (Found.Owf222.cf_nil _) (cf_cons2 RG0 _ _ cM (Found.Owf222.cf_nil _))

/-- **the round query on RG0 is one program under NPinP.** -/
theorem cf_roundQG0 (hp : NPinP) : CompF RG0 (Found.Pnp3115.qT (Found.Pnp3117.thrQ (qsF0 gR) hR)) :=
  Found.Pnp3117.cf_qT_thr hp RG0 (qsF0 gR) hR (.c 1) cf_qsFG0
    (cf_mono _ _ _ cf_hR0 (fun _ _ => True.intro)) (fun z hz => by
    have ⟨ws, e⟩ := hz.2
    have hv : qsF0 gR z = enc [] (enc (cList (fun x => x) (mapL (fun x => Found.Pnp3122.hW (enc (ctxF0 z) (enc x []))) ws)) []) := by
      show enc [] (enc (mapR wrapW [] (enc (ctxF0 z) (enc (gR z) []))) []) = _
      rw [e, mapW_cl]
    rw [hv]
    exact rm_ans _)

/-- the loop query with ctxF0. -/
def qL0 (gF : List Bool -> List Bool) (hhF : List Bool -> Nat) (z : List Bool) : List Bool :=
  Found.Pnp3115.qT (Found.Pnp3117.thrQ (qsF0 gF) hhF) (Found.Pnp3156.reG z)

/-- **the loop query on RG0 after reG is one program under NPinP.** -/
theorem cf_qLG0 (hp : NPinP) : CompF (fun z => RG0 (Found.Pnp3156.reG z)) (qL0 gR hR) :=
  cf_comp (fun z => RG0 (Found.Pnp3156.reG z)) RG0 Found.Pnp3156.reG _
    (cf_mono _ _ Found.Pnp3156.reG Found.Pnp3156.cf_reG (fun _ _ => True.intro)) (cf_roundQG0 hp) (fun _ h => h)

theorem qsF0_eq (gF : List Bool -> List Bool) (z : List Bool) (h : QIn z) : qsF0 gF z = qsF gF z := by
  show enc [] (enc (mapR wrapW [] (enc (ctxF0 z) (enc (gF z) []))) []) = enc [] (enc (mapR wrapW [] (enc (ctxF z) (enc (gF z) []))) [])
  rw [ctxF0_eq z h]

/-- **on the old domain the loop query is that of Pnp3156.** -/
theorem qL0_eq (gF : List Bool -> List Bool) (hhF : List Bool -> Nat) (z : List Bool) (h : QIn (Found.Pnp3156.reG z)) :
    qL0 gF hhF z = Found.Pnp3156.qL gF hhF z := by
  unfold qL0 Found.Pnp3156.qL Found.Pnp3115.qT Found.Pnp3117.thrQ
  rw [qsF0_eq gF _ h]

end Found.Pnp3175

#print axioms Found.Pnp3175.qin0_fst
#print axioms Found.Pnp3175.cf_gR0
#print axioms Found.Pnp3175.rg0_of
#print axioms Found.Pnp3175.cf_hR0
#print axioms Found.Pnp3175.cf_qsFG0
#print axioms Found.Pnp3175.cf_roundQG0
#print axioms Found.Pnp3175.cf_qLG0
#print axioms Found.Pnp3175.qsF0_eq
#print axioms Found.Pnp3175.qL0_eq
